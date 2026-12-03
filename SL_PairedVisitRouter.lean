module

public import SL_PairedShiftedLinkage
public import SL_PairedAnchoredPhysicalLinkage

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- A physical paired layer supports the original ordered visits, including
same-side demands. The free sample pays for their reserved neighbours and the
fresh protected matching on the balanced remainder. -/
theorem physical_paired_sampled_visit_linkage : ∃ H : ℝ, 0 < H ∧
    ∀ {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (G J : SimpleGraph (V n))
      (F L S T : Finset (V n)) (side : V n → Bool) (ends : I × Bool ↪ ↥L) (r : I)
      (d : V n → Option (V n)) (x δ : ℝ),
      let A := L.filter (fun v => side v = false)
      let B := L.filter (fun v => side v = true)
      let R := survivingRectangleRelation G.Adj J.Adj d
      S ⊆ A → T ⊆ B → Disjoint L F → (∀ i, (ends (i,false)).val ∉ S ∪ T) →
      (B.card:ℤ) - (A.card:ℤ) =
        ((Finset.univ.filter (fun i => side (ends (i,false)).val = true ∧ side (ends (i,true)).val = true)).card:ℤ) -
        ((Finset.univ.filter (fun i => side (ends (i,false)).val = false ∧ side (ends (i,true)).val = false)).card:ℤ) →
      0 < x → x ≤ 1 → x/2 ≤ δ → δ ≤ x → H ≤ x^6*S.card →
      (A.card:ℝ) ≤ (1+narrowSampleGain x/8)*S.card →
      TwoSidedRectangle R S T (narrowSampleGain x) (narrowSampleMass x) (narrowSampleWindow x) →
      (∀ u ∈ A, neighborCountRange T (R u) δ 2) →
      (∀ v ∈ B, neighborCountRange S (fun u => R u v) δ 2) →
      (Fintype.card I:ℝ) ≤ (narrowSampleGain x/2)^2*S.card/128 →
      PhysicalVisitLinkage (GoodEdge G J F) L
        (fun i => (ends (i,false)).val) (fun i => (ends (i,true)).val) := by
  obtain ⟨H,hH,link⟩ := physical_paired_anchored_spanning_linkage
  refine ⟨H,hH,?_⟩
  intro n I _ _ G J F L S T side ends r d x δ A B R hS hT live free balance
    hx hx1 hlo hhi scale size rect rows cols count
  classical
  have symm (u v) (h : GoodEdge G J F u v) : GoodEdge G J F v u :=
    ⟨h.2.1,h.1,h.2.2.1.symm,fun k => h.2.2.2 k.symm⟩
  have edge (u v : V n) (hu : u ∈ L) (hv : v ∈ L) (hr : R u v) : GoodEdge G J F u v :=
    ⟨Finset.disjoint_left.mp live hu,Finset.disjoint_left.mp live hv,hr.1,hr.2.1⟩
  have sample : S ∪ T ⊆ L := by
    intro u hu
    rcases Finset.mem_union.mp hu with hs|ht
    · exact (Finset.mem_filter.mp (hS hs)).1
    · exact (Finset.mem_filter.mp (hT ht)).1
  have room : (3:ℝ)*Fintype.card I ≤ (S.card:ℝ)*(δ/2) := by
    let g := narrowSampleGain x/2
    have g0 : 0 ≤ g := by dsimp [g,narrowSampleGain]; positivity
    have gx : g ≤ x := by dsimp [g,narrowSampleGain]; linarith only [hx.le]
    have g2 : g^2 ≤ x := by
      nlinarith only [mul_nonneg g0 (sub_nonneg.mpr (gx.trans hx1)),gx]
    change (Fintype.card I:ℝ) ≤ g^2*S.card/128 at count
    nlinarith only [count,mul_le_mul_of_nonneg_right g2 (Nat.cast_nonneg S.card),
      mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg S.card),mul_nonneg hx.le (Nat.cast_nonneg S.card (α:=ℝ))]
  have degree (j : I) :
      3*Fintype.card I ≤ ((S ∪ T).filter (fun v => side v ≠ side (ends (j,false)).val ∧
        GoodEdge G J F (ends (j,false)).val v)).card := by
    let a := (ends (j,false)).val
    let N := (S ∪ T).filter (fun v => side v ≠ side a ∧ GoodEdge G J F a v)
    have ha : a ∈ L := (ends (j,false)).property
    have big : (S.card:ℝ)*(δ/2) ≤ (N.card:ℝ) := by
      cases h : side a with
      | false =>
        have q := (rows a (Finset.mem_filter.mpr ⟨ha,h⟩)).1
        have sub : T.filter (R a) ⊆ N := by
          intro v hv
          obtain ⟨ht,he⟩ := Finset.mem_filter.mp hv
          obtain ⟨hl,hs⟩ := Finset.mem_filter.mp (hT ht)
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ht,by simp [hs,h],edge a v ha hl he⟩
        rw [rect.1] 
        exact q.trans (Nat.cast_le.mpr (Finset.card_le_card sub))
      | true =>
        have q := (cols a (Finset.mem_filter.mpr ⟨ha,h⟩)).1
        have sub : S.filter (fun u => R u a) ⊆ N := by
          intro v hv
          obtain ⟨ht,he⟩ := Finset.mem_filter.mp hv
          obtain ⟨hl,hs⟩ := Finset.mem_filter.mp (hS ht)
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ht,by simp [hs,h],symm _ _ (edge v a hl ha he)⟩
        exact q.trans (Nat.cast_le.mpr (Finset.card_le_card sub))
    exact_mod_cast room.trans big
  apply paired_shifted_visit_linkage L (S ∪ T) side (GoodEdge G J F) symm sample ends free balance
  · intro j _
    have nc : (Finset.univ.image (fun w => (ends w).val)).card ≤ 2*Fintype.card I := by
      calc
        _ ≤ (Finset.univ : Finset (I × Bool)).card := Finset.card_image_le
        _ = 2*Fintype.card I := by simp [Nat.mul_comm]
    have sc := Finset.card_le_univ (Finset.univ.filter
      (fun i : I => side (ends (i,false)).val = side (ends (i,true)).val))
    exact (by omega : _ ≤ 3*Fintype.card I).trans (degree j)
  · intro rem subset retained eq e hside
    let A' := rem.filter (fun v => side v = false)
    let B' := rem.filter (fun v => side v = true)
    have left : A' ⊆ A := Finset.filter_subset_filter _ subset
    have right : B' ⊆ B := Finset.filter_subset_filter _ subset
    have ssub : S ⊆ A' := fun v hv => Finset.mem_filter.mpr
      ⟨retained (Finset.mem_union_left _ hv),(Finset.mem_filter.mp (hS hv)).2⟩
    have tsub : T ⊆ B' := fun v hv => Finset.mem_filter.mpr
      ⟨retained (Finset.mem_union_right _ hv),(Finset.mem_filter.mp (hT hv)).2⟩
    have dis : Disjoint A' B' := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact Bool.noConfusion ((Finset.mem_filter.mp hv).2.symm.trans (Finset.mem_filter.mp hw).2)
    have union : A' ∪ B' = rem := by
      ext v
      cases h : side v <;> simp [A',B',h]
    have clean : Disjoint (A' ∪ B') F := by
      rw [union]
      exact Finset.disjoint_left.mpr (fun v hv => Finset.disjoint_left.mp live (subset hv))
    let s : I ↪ ↥A' := ⟨fun j => ⟨(e (j,false)).val,
      Finset.mem_filter.mpr ⟨(e (j,false)).property,hside j false⟩⟩,by
      intro i j h
      have he : e (i,false) = e (j,false) := Subtype.ext (congrArg (fun u : ↥A' => u.val) h)
      exact congrArg Prod.fst (e.injective he)⟩
    let t : I ↪ ↥B' := ⟨fun j => ⟨(e (j,true)).val,
      Finset.mem_filter.mpr ⟨(e (j,true)).property,hside j true⟩⟩,by
      intro i j h
      have he : e (i,true) = e (j,true) := Subtype.ext (congrArg (fun u : ↥B' => u.val) h)
      exact congrArg Prod.fst (e.injective he)⟩
    have size' := ((Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card left)).trans size
    have count' := count.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card ssub))
        (sq_nonneg (narrowSampleGain x/2))) (by norm_num : (0:ℝ) ≤ 128))
    obtain ⟨p,hp,inside,cover⟩ := link G J F A' B' S T s t r (fun _ => false) d x δ
      ssub tsub eq.symm dis clean hx hx1 hlo hhi scale size' rect (fun u hu => rows u (left hu))
      (fun v hv => cols v (right hv)) count'
    rw [union] at inside cover
    exact ⟨p,hp,inside,cover⟩

end
end DenseVTSpanning
