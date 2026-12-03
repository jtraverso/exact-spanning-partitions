module

public import SL_RobustShortRoutes

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- Route several pairs simultaneously with the same prescribed length.
Ends may be shared across pairs, for example for a specified list of marks.
An interior vertex avoids all terminals, and interiors of different paths
are disjoint. Each pair may prescribe its own sequence of orientations. -/
theorem disjoint_short_routes {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (R : I → ℕ → V → V → Prop) (A W T : Finset V) (s v : I → V)
    (g b τ : ℝ) (h : ℕ) (hm : 0 < A.card) (hb : 0 < b) (hg : 0 < g) (hgt : g ≤ τ)
    (hbt : b/2 ≤ τ)
    (hcost : ((W.card+T.card+Fintype.card I*(h+2) : ℕ) : ℝ) ≤ g*A.card/2)
    (hr : ∀ i j, TwoSidedRectangle (R i j) A A g b τ)
    (hout : ∀ i, 2*τ*A.card ≤ ((A.filter (R i 0 (s i))).card : ℝ))
    (hin : ∀ i j, ∀ w ∈ A, 2*τ*A.card ≤ ((A.filter (fun u => R i j u w)).card : ℝ))
    (hlen : 2 < (h:ℝ)*g) (hq : (h:ℝ)+2 < b*A.card/2)
    (hs : ∀ i, s i ∈ A \ W ∧ s i ∈ T) (hv : ∀ i, v i ∈ A \ W ∧ v i ∈ T)
    (hne : ∀ i, s i ≠ v i) :
    ∃ p : I → Fin (h+2) ↪ V,
      (∀ i, (∀ j, p i j ∈ A \ W) ∧ p i ⟨0,by omega⟩ = s i ∧
        p i ⟨h+1,by omega⟩ = v i ∧
        (∀ j k : Fin (h+2), j.val+1=k.val → R i j.val (p i j) (p i k)) ∧
        ∀ j, p i j ∈ T → p i j=s i ∨ p i j=v i) ∧
      ∀ i j, i ≠ j →
        Disjoint ((Finset.univ.image (p i)) \ T) ((Finset.univ.image (p j)) \ T) := by
  let body (f : Fin (h+2) → V) := (Finset.univ.image f) \ T
  let good (i : I) (f : Fin (h+2) → V) :=
    Function.Injective f ∧ (∀ j, f j ∈ A \ W) ∧ f ⟨0,by omega⟩ = s i ∧
      f ⟨h+1,by omega⟩ = v i ∧
      (∀ j k : Fin (h+2), j.val+1=k.val → R i j.val (f j) (f k)) ∧
      ∀ j, f j ∈ T → f j=s i ∨ f j=v i
  have build (K : Finset I) : ∃ z : I → Fin (h+2) → V,
      (∀ i ∈ K, good i (z i)) ∧
      ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (body (z i)) (body (z j)) := by
    induction K using Finset.induction_on with
    | empty => exact ⟨fun i _ => s i,by simp,by simp⟩
    | @insert i K hi ih =>
      obtain ⟨z,hz,hd⟩ := ih
      let U := K.biUnion (fun j => body (z j))
      let blocked := (W ∪ (T \ {s i,v i})) ∪ U
      have hU : U.card ≤ Fintype.card I*(h+2) := calc
        _ ≤ ∑ j ∈ K, (body (z j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ K, (h+2) := by
          apply Finset.sum_le_sum
          intro j _
          calc
            _ ≤ (Finset.univ.image (z j)).card := Finset.card_le_card Finset.sdiff_subset
            _ ≤ (Finset.univ : Finset (Fin (h+2))).card := Finset.card_image_le
            _ = _ := by simp
        _ = K.card*(h+2) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
      have hcost' : (blocked.card : ℝ) ≤ g*A.card/2 := by
        apply le_trans _ hcost
        apply Nat.cast_le.mpr
        have hb₁ := Finset.card_union_le (W ∪ (T \ {s i,v i})) U
        have hb₂ := Finset.card_union_le W (T \ {s i,v i})
        have ht : (T \ {s i,v i}).card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
        dsimp only [blocked]
        omega
      have avoid (w : V) (hw : w ∈ A \ W) (ht : w ∈ T) (hend : w=s i ∨ w=v i) :
          w ∈ A \ blocked := by
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,?_⟩
        intro hbad
        rcases Finset.mem_union.mp hbad with h₁|h₂
        · rcases Finset.mem_union.mp h₁ with hW|hT
          · exact (Finset.mem_sdiff.mp hw).2 hW
          · exact (Finset.mem_sdiff.mp hT).2 (by simpa using hend)
        · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h₂
          exact (Finset.mem_sdiff.mp hj).2 ht
      obtain ⟨q,hqD,hqs,hqv,hstep⟩ := simple_route_of_rectangles (R i) A blocked (s i) (v i)
        g b τ h hm hb hg hgt hbt hcost' (hr i) (hout i) (hin i) hlen hq
        (avoid _ (hs i).1 (hs i).2 (Or.inl rfl)) (avoid _ (hv i).1 (hv i).2 (Or.inr rfl)) (hne i)
      have hgood : good i q := by
        refine ⟨q.injective,?_,hqs,hqv,hstep,?_⟩
        · intro j
          obtain ⟨hA,hB⟩ := Finset.mem_sdiff.mp (hqD j)
          exact Finset.mem_sdiff.mpr ⟨hA,fun hw => hB
            (Finset.mem_union_left _ (Finset.mem_union_left _ hw))⟩
        · intro j ht
          by_contra! hfail
          have hnot : q j ∉ ({s i,v i} : Finset V) := by simpa using hfail
          exact (Finset.mem_sdiff.mp (hqD j)).2 (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ht,hnot⟩)))
      have hnew (j : I) (hj : j ∈ K) : Disjoint (body q) (body (z j)) := by
        apply Finset.disjoint_left.mpr
        intro w hw hprev
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hw).1
        exact (Finset.mem_sdiff.mp (hqD k)).2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j,hj,hprev⟩))
      let z' (j : I) : Fin (h+2) → V := if j=i then q else z j
      refine ⟨z',?_,?_⟩
      · intro j hj
        by_cases he : j=i
        · subst j
          simpa [z'] using hgood
        · simpa [z',he] using hz j ((Finset.mem_insert.mp hj).resolve_left he)
      · intro j hj k hk hne'
        by_cases ej : j=i <;> by_cases ek : k=i
        · exact (hne' (ej.trans ek.symm)).elim
        · subst j
          simpa [z',ek] using hnew k ((Finset.mem_insert.mp hk).resolve_left ek)
        · subst k
          simpa [z',ej] using (hnew j ((Finset.mem_insert.mp hj).resolve_left ej)).symm
        · simpa [z',ej,ek] using hd j ((Finset.mem_insert.mp hj).resolve_left ej)
            k ((Finset.mem_insert.mp hk).resolve_left ek) hne'
  obtain ⟨z,hz,hd⟩ := build Finset.univ
  exact ⟨fun i => ⟨z i,(hz i (Finset.mem_univ i)).1⟩,
    fun i => (hz i (Finset.mem_univ i)).2,fun i j => hd i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

end
end DenseVTSpanning
