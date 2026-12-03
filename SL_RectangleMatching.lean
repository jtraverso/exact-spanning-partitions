module

public import SL_RectangleRestriction

@[expose] public section

namespace DenseVTSpanning

open scoped Classical

noncomputable section

/-- A balanced rectangular layer admits a perfect physical matching with no edge
between the two protected sets. Only the product of the two protected sizes is
charged against the rectangle mass. The input relation may already omit faults. -/
theorem rectangle_perfectMatching_avoid {U V : Type*} [DecidableEq U] [DecidableEq V]
    (R : U → V → Prop) [DecidableRel R] (A : Finset U) (B : Finset V)
    (S : Finset U) (T : Finset V) (g b τ : ℝ)
    (hg : 0 ≤ g) (hrect : TwoSidedRectangle R A B g b τ)
    (hrow : ∀ u ∈ A, τ * (A.card : ℝ) + T.card ≤ (B.filter (R u)).card)
    (hcol : ∀ v ∈ B, τ * (A.card : ℝ) + S.card ≤ (A.filter (fun u => R u v)).card)
    (hcost : (S.card : ℝ) * T.card < b * (A.card : ℝ)^2) :
    ∃ e : A ≃ B, ∀ u : A, R u.val (e u).val ∧ ¬ (u.val ∈ S ∧ (e u).val ∈ T) := by
  classical
  let near : A → Finset V := fun u =>
    B.filter (fun v => R u.val v ∧ ¬ (u.val ∈ S ∧ v ∈ T))
  have hall (W : Finset A) : W.card ≤ (W.biUnion near).card := by
    by_contra! hdef
    let X : Finset U := W.image Subtype.val
    let N := W.biUnion near
    let Y := B \ N
    have hX : X ⊆ A := by
      intro u hu
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      exact a.property
    have hN : N ⊆ B := by
      intro v hv
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp ha).1
    have hY : Y ⊆ B := Finset.sdiff_subset
    have hXcard : X.card = W.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hdef' : N.card < X.card := by simpa only [hXcard] using hdef
    have hYcard : Y.card + N.card = B.card := Finset.card_sdiff_add_card_eq_card hN
    have hAc := Finset.card_sdiff_add_card_eq_card hX
    have hsize := hrect.1
    have hXle := Finset.card_le_card hX
    have hXpos : 0 < X.card := by omega
    have hYpos : 0 < Y.card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hXpos
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hYpos
    have blocked {x : U} {y : V} (hx : x ∈ X) (hy : y ∈ Y) (he : R x y) :
        x ∈ S ∧ y ∈ T := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      by_contra hallowed
      apply (Finset.mem_sdiff.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hY hy, he, hallowed⟩⟩
    have hrowCover : B.filter (R u) ⊆ N ∪ T := by
      intro y hy
      obtain ⟨hyB, he⟩ := Finset.mem_filter.mp hy
      by_cases hn : y ∈ N
      · exact Finset.mem_union_left _ hn
      · exact Finset.mem_union_right _ (blocked hu (Finset.mem_sdiff.mpr ⟨hyB, hn⟩) he).2
    have hcolCover : A.filter (fun x => R x v) ⊆ (A \ X) ∪ S := by
      intro x hx
      obtain ⟨hxA, he⟩ := Finset.mem_filter.mp hx
      by_cases hxX : x ∈ X
      · exact Finset.mem_union_right _ (blocked hxX hv he).1
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxX⟩)
    have rowCost : ((B.filter (R u)).card : ℝ) ≤ N.card + (T.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hrowCover).trans (Finset.card_union_le _ _)
    have colCost : ((A.filter (fun x => R x v)).card : ℝ) ≤ (A \ X).card + (S.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcolCover).trans (Finset.card_union_le _ _)
    have hi : (N.card : ℝ) < X.card := by exact_mod_cast hdef'
    have hrest : ((A \ X).card : ℝ) + X.card = A.card := by exact_mod_cast hAc
    have hnearNat : A.card ≤ X.card + Y.card := by omega
    have hnear : (A.card : ℝ) ≤ X.card + (Y.card : ℝ) := by exact_mod_cast hnearNat
    have hmiddle : τ * (A.card : ℝ) ≤ X.card ∧ (X.card : ℝ) ≤ (1-τ) * A.card := by
      constructor
      · linarith only [hrow u (hX hu), rowCost, hi]
      · linarith only [hcol v (hY hv), colCost, hrest]
    have hmass := hrect.2 X hX Y hY (Or.inl hmiddle)
      (by nlinarith only [hnear, mul_nonneg hg (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)])
    have hprotected : rectangleEdges R X Y ⊆ S.product T := by
      intro p hp
      obtain ⟨hxy, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      exact Finset.mem_product.mpr (blocked hx hy he)
    have hupper : (rectangleEdges R X Y).card ≤ S.card * T.card := by
      exact (Finset.card_le_card hprotected).trans_eq (Finset.card_product S T)
    have hupper' : ((rectangleEdges R X Y).card : ℝ) ≤ (S.card : ℝ) * T.card := by
      exact_mod_cast hupper
    exact (not_lt_of_ge (hmass.trans hupper')) hcost
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  let m : A → B := fun u => ⟨f u, (Finset.mem_filter.mp (hmem u)).1⟩
  have hmi : Function.Injective m := fun _ _ h => hf (congrArg Subtype.val h)
  have hcard : Fintype.card A = Fintype.card B := by simpa using hrect.1
  let e := Equiv.ofBijective m ((Fintype.bijective_iff_injective_and_card m).2 ⟨hmi, hcard⟩)
  exact ⟨e, fun u => (Finset.mem_filter.mp (hmem u)).2⟩

end

end DenseVTSpanning
