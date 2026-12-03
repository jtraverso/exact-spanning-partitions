module

public import SL_RectangleRestriction

@[expose] public section

namespace DenseVTSpanning

open scoped Classical BigOperators

noncomputable section

/-- Each middle row set gains more than g*m columns, and every one of these
columns is reached by at least b*m/2 distinct physical incidences. -/
theorem robust_columns_grow_of_rectangle {U V : Type*} [DecidableEq U] [DecidableEq V]
    (R : U → V → Prop) [DecidableRel R] (A : Finset U) (B : Finset V)
    (g b τ : ℝ) (hb : 0 < b) (hm : 0 < A.card)
    (hrect : TwoSidedRectangle R A B g b τ)
    (X : Finset U) (hX : X ⊆ A)
    (hmid : τ * (A.card : ℝ) ≤ X.card ∧ (X.card : ℝ) ≤ (1-τ) * A.card) :
    (X.card : ℝ) + g * A.card <
      ((B.filter (fun v => b * A.card / 2 ≤ ((X.filter (fun u => R u v)).card : ℝ))).card : ℝ) := by
  classical
  let q : ℝ := b * A.card / 2
  let N := B.filter (fun v => q ≤ ((X.filter (fun u => R u v)).card : ℝ))
  let Y := B \ N
  change (X.card : ℝ) + g * A.card < N.card
  by_contra! hdef
  have hN : N ⊆ B := Finset.filter_subset _ _
  have hY : Y ⊆ B := Finset.sdiff_subset
  have hm' : (0 : ℝ) < A.card := by exact_mod_cast hm
  have htotal : (Y.card : ℝ) + N.card = A.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hN).trans hrect.1.symm
  have hnear : (1-g) * (A.card : ℝ) ≤ X.card + (Y.card : ℝ) := by linarith
  have hmass := hrect.2 X hX Y hY (Or.inl hmid) hnear
  have hsmall (v) (hv : v ∈ Y) : ((X.filter (fun u => R u v)).card : ℝ) ≤ q := by
    apply le_of_lt
    apply lt_of_not_ge
    intro h
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hY hv, h⟩)
  have hcount : (rectangleEdges R X Y).card = ∑ v ∈ Y, (X.filter (fun u => R u v)).card := by
    simp only [rectangleEdges, Finset.card_filter]
    exact Finset.sum_product_right X Y (fun z : U × V => if R z.1 z.2 then (1 : ℕ) else 0)
  have hbound : ((rectangleEdges R X Y).card : ℝ) ≤ Y.card * q := by
    rw [hcount, Nat.cast_sum]
    calc
      _ ≤ ∑ _v ∈ Y, q := Finset.sum_le_sum hsmall
      _ = _ := by simp [nsmul_eq_mul]
  have hYle : (Y.card : ℝ) ≤ A.card := by
    exact_mod_cast (Finset.card_le_card hY).trans_eq hrect.1.symm
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have htop := hbound.trans (mul_le_mul_of_nonneg_right hYle hq)
  dsimp [q] at htop
  nlinarith only [hmass, htop, mul_pos hb (sq_pos_of_pos hm')]

end

end DenseVTSpanning
