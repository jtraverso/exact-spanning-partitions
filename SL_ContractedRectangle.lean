module

public import SL_LastPairLinkage
public import SL_MatchingDiagonal
public import SL_RectangleRestriction

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- One quotient index is removed by merging the two prescribed ends. -/
theorem endpoint_quotient_order {V : Type*} [DecidableEq V] (A : Finset V) (b : A) :
    Fintype.card (EndpointQuotient b) + 1 = A.card := by
  have hp : 0 < A.card := Finset.card_pos.mpr ⟨b.val,b.property⟩
  change Fintype.card {x : A // ¬ x = b} + 1 = A.card
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
  omega

private theorem filtered_retention {I V : Type*} [Fintype I] [Fintype V]
    [DecidableEq I] [DecidableEq V] (e : I ↪ V) (i : I) (P : V → Prop) :
    let K := Finset.univ.filter (fun j => j ≠ i ∧ P (e j))
    K.card ≤ (Finset.univ.filter P).card ∧ (Finset.univ.filter P).card ≤
      K.card + (Fintype.card V - Fintype.card I + 1) := by
  classical
  let K := Finset.univ.filter (fun j => j ≠ i ∧ P (e j))
  let B := Finset.univ.map e
  let L := (Finset.univ : Finset V) \ B
  let N := Finset.univ.filter P
  have hsub : K.map e ⊆ N := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.2⟩
  have hcover : N ⊆ K.map e ∪ (L ∪ {e i}) := by
    intro v hv
    by_cases hB : v ∈ B
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hB
      by_cases he : j=i
      · subst j
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, (Finset.mem_filter.mp hv).2⟩,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hB⟩))
  have hL : L.card = Fintype.card V - Fintype.card I := by simp [L,B,Finset.card_sdiff_of_subset]
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hinter := Finset.card_union_le L {e i}
  simp only [Finset.card_map,Finset.card_singleton,hL] at hcard hinter
  change K.card ≤ N.card ∧ N.card ≤ K.card + (Fintype.card V - Fintype.card I + 1)
  exact ⟨by simpa only [Finset.card_map] using Finset.card_le_card hsub,by omega⟩

/-- Restrict rows and columns independently through the two residual
representatives. Omitting loops then removes at most one additional neighbor
per vertex. The size loss is measured once for the whole contraction. -/
theorem endpoint_quotient_geometry {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (A : Finset V) (a b : A)
    (g β τ γ cap : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : 0 ≤ β) (ht : 0 ≤ τ) (ht1 : τ ≤ 1/4)
    (hkeep : (1-g/4)*(Fintype.card V : ℝ) ≤ Fintype.card (EndpointQuotient b))
    (hmass : 2 ≤ β*(Fintype.card V : ℝ))
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g β τ)
    (hout : ∀ u, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (R u)).card : ℝ))
    (hin : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card : ℝ))
    (hmax : ∀ u, ((Finset.univ.filter (R u)).card : ℝ) ≤ cap*(Fintype.card V:ℝ)) :
    let D := onePairIncomingRel (fun u v : ↥A => R u.val v.val) a b
    let m := (Fintype.card V : ℝ)
    let m' := (Fintype.card (EndpointQuotient b) : ℝ)
    TwoSidedRectangle D Finset.univ Finset.univ (g/2) (β/2) (2*τ) ∧
    (∀ i, γ*m - (m-m'+1) ≤ ((Finset.univ.filter (D i)).card : ℝ)) ∧
    (∀ j, γ*m - (m-m'+1) ≤ ((Finset.univ.filter (fun i => D i j)).card : ℝ)) ∧
    ∀ i, ((Finset.univ.filter (D i)).card : ℝ) ≤ cap*m := by
  classical
  let Q := EndpointQuotient b
  let e : Q ↪ V := (endpointOutgoing b).trans ⟨Subtype.val,Subtype.val_injective⟩
  let f : Q ↪ V := (endpointIncoming a b).trans ⟨Subtype.val,Subtype.val_injective⟩
  let D := onePairIncomingRel (fun u v : ↥A => R u.val v.val) a b
  let A₀ := Finset.univ.map e
  let B₀ := Finset.univ.map f
  let fault := fun (_ _ : V) => False
  let d := matchingDiagonal e f
  have hm : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have cost : (((0:ℕ):ℝ)+1) * ((Finset.univ : Finset V).card : ℝ) ≤
      β * ((Finset.univ : Finset V).card : ℝ)^2 / 2 := by
    rw [Finset.card_univ]
    nlinarith only [mul_le_mul_of_nonneg_right hmass hm]
  have hres := rectangle_restrict_faults R fault d Finset.univ Finset.univ A₀ B₀
    (Finset.subset_univ _) (Finset.subset_univ _) (by simp [A₀,B₀]) g β τ
    hg hg1 hb ht ht1 (by simpa [A₀,Q] using hkeep) 0 (by simp [fault]) cost hrect
  have hmap := rectangle_pullback (survivingRectangleRelation R fault d) e f
    Finset.univ Finset.univ (g/2) (β/2) (2*τ) hres
  have rel : (fun i j => survivingRectangleRelation R fault d (e i) (f j)) = D := by
    funext i j
    apply propext
    simp only [survivingRectangleRelation,fault,d,matchingDiagonal_omits_iff,not_false_eq_true,true_and]
    change (R (e i) (f j) ∧ j ≠ i) ↔ (i ≠ j ∧ R (e i) (f j))
    exact ⟨fun h => ⟨Ne.symm h.2,h.1⟩,fun h => ⟨h.2,Ne.symm h.1⟩⟩
  have hgeo : TwoSidedRectangle D Finset.univ Finset.univ (g/2) (β/2) (2*τ) := by
    change @TwoSidedRectangle Q Q D (fun i j => Classical.propDecidable (D i j)) _ _ _ _ _
    rw [← rel]
    exact hmap
  have hd : Fintype.card Q ≤ Fintype.card V := Fintype.card_le_of_injective _ e.injective
  let loss := Fintype.card V - Fintype.card Q + 1
  have hloss : (loss : ℝ) = (Fintype.card V : ℝ) - Fintype.card Q + 1 := by
    simp only [loss,Nat.cast_add,Nat.cast_sub hd,Nat.cast_one]
  have rows (i : Q) : (Finset.univ.filter (D i)).card ≤ (Finset.univ.filter (R (e i))).card ∧
      (Finset.univ.filter (R (e i))).card ≤ (Finset.univ.filter (D i)).card + loss := by
    have h := filtered_retention f i (R (e i))
    have eq : (Finset.univ.filter (fun j => j ≠ i ∧ R (e i) (f j))) = Finset.univ.filter (D i) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change (j ≠ i ∧ R (e i) (f j)) ↔ (i ≠ j ∧ R (e i) (f j))
      exact ⟨fun h => ⟨Ne.symm h.1,h.2⟩,fun h => ⟨Ne.symm h.1,h.2⟩⟩
    simpa only [eq] using h
  have cols (j : Q) : (Finset.univ.filter (fun v => R v (f j))).card ≤
      (Finset.univ.filter (fun i => D i j)).card + loss := by
    have eq : Finset.univ.filter (fun i => i ≠ j ∧ R (e i) (f j)) =
        Finset.univ.filter (fun i => D i j) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    have h := (filtered_retention e j (fun v => R v (f j))).2
    simpa only [eq] using h
  refine ⟨hgeo,?_,?_,?_⟩
  · intro i
    have h' := (Nat.cast_le (α := ℝ)).mpr (rows i).2
    rw [Nat.cast_add,hloss] at h'
    change γ*(Fintype.card V : ℝ) - ((Fintype.card V : ℝ) - Fintype.card Q + 1) ≤
      ((Finset.univ.filter (D i)).card : ℝ)
    linarith only [hout (e i),h']
  · intro j
    have h' := (Nat.cast_le (α := ℝ)).mpr (cols j)
    rw [Nat.cast_add,hloss] at h'
    change γ*(Fintype.card V : ℝ) - ((Fintype.card V : ℝ) - Fintype.card Q + 1) ≤
      ((Finset.univ.filter (fun i => D i j)).card : ℝ)
    linarith only [hin (f j),h']
  · intro i
    exact ((Nat.cast_le (α := ℝ)).mpr (rows i).1).trans (hmax (e i))

end
end DenseVTSpanning
