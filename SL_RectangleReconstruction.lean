module

public import Mathlib

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators Classical

noncomputable section
variable {V : Type*} [DecidableEq V]

/-- The two coordinates can use the same population, including overlapping sets. -/
def weightedRectangle (D : V → V → ℝ) (X Y : Finset V) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, D x y

def rectangleColumnMean (D : V → V → ℝ) (X : Finset V) (y : V) : ℝ :=
  (∑ x ∈ X, D x y) / X.card

def rectangleRowMean (D : V → V → ℝ) (B : Finset V) (m : ℝ) (x : V) : ℝ :=
  (∑ y ∈ B, D x y) / m

/-- Unweighted cardinal fractions determine which rectangles must have mass. -/
def WeightedRectangleTest (D : V → V → ℝ) (P : Finset V) (g b τ : ℝ) : Prop :=
  ∀ X ⊆ P, ∀ Y ⊆ P,
    τ ≤ (X.card : ℝ)/P.card → (X.card : ℝ)/P.card ≤ 1-τ →
    1-g ≤ (X.card : ℝ)/P.card + (Y.card : ℝ)/P.card →
    b ≤ weightedRectangle D X Y / (P.card : ℝ)^2

/-- Replacing the sample columns by the initial segment of the witness ranking
costs a factor four and an additive four divided by the witness length. -/
theorem witness_ranked_rectangle_bound (D : V → V → ℝ) (W X Y Z : Finset V)
    (hX : X ⊆ W) (hY : Y ⊆ W) (hZ : Z ⊆ W) (hx : 0 < X.card)
    (q : ℝ) (hq : 0 < q) (f : V → ℝ)
    (hrank : (∑ y ∈ Z, f y) ≤ ∑ y ∈ Y, f y)
    (herr : (∑ y ∈ W, (max 0 (rectangleColumnMean D X y - 2*f y) +
      max 0 (f y - 2*rectangleColumnMean D X y))) ≤ 2*W.card/q) :
    weightedRectangle D X Z / (W.card : ℝ)^2 ≤
      4*(weightedRectangle D X Y / (W.card : ℝ)^2) + 4/q := by
  let p := rectangleColumnMean D X
  let lo (y : V) := max 0 (p y - 2*f y)
  let hi (y : V) := max 0 (f y - 2*p y)
  have h₁ : (∑ y ∈ Z, p y) ≤ 2*(∑ y ∈ Z, f y) + ∑ y ∈ Z, lo y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    have h : p y - 2*f y ≤ lo y := le_max_right _ _
    linarith
  have h₂ : (∑ y ∈ Y, f y) ≤ 2*(∑ y ∈ Y, p y) + ∑ y ∈ Y, hi y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    have h : f y - 2*p y ≤ hi y := le_max_right _ _
    linarith
  have hlo := Finset.sum_le_sum_of_subset_of_nonneg (f := lo) hZ
    (fun y _ _ => (le_max_left _ _ : 0 ≤ lo y))
  have hhi := Finset.sum_le_sum_of_subset_of_nonneg (f := hi) hY
    (fun y _ _ => (le_max_left _ _ : 0 ≤ hi y))
  have h0 : 0 ≤ ∑ y ∈ W, lo y := Finset.sum_nonneg (fun y _ => (le_max_left _ _ : 0 ≤ lo y))
  change (∑ y ∈ W, (lo y + hi y)) ≤ _ at herr
  rw [Finset.sum_add_distrib] at herr
  have hp : (∑ y ∈ Z, p y) ≤ 4*(∑ y ∈ Y, p y) + 4*W.card/q := by
    rw [show 4*(W.card : ℝ)/q = 2*(2*(W.card : ℝ)/q) by ring]
    linarith only [h₁,h₂,hlo,hhi,h0,hrank,herr]
  have hxR : (0:ℝ) < X.card := Nat.cast_pos.mpr hx
  have hle : (X.card : ℝ) ≤ W.card := Nat.cast_le.mpr (Finset.card_le_card hX)
  have hs := hxR.trans_le hle
  have cols (T : Finset V) : weightedRectangle D X T = (X.card : ℝ) * (∑ y ∈ T, p y) := by
    unfold weightedRectangle
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    dsimp [p, rectangleColumnMean]
    field_simp [hxR.ne'] <;> ring
  have he : (X.card : ℝ) * (4 * W.card / q) ≤ 4 * (W.card : ℝ)^2 / q := by
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hq]
    nlinarith only [mul_le_mul_of_nonneg_right hle hs.le]
  have hm : weightedRectangle D X Z ≤ 4*weightedRectangle D X Y + 4*(W.card : ℝ)^2/q := by
    rw [cols, cols]
    nlinarith only [mul_le_mul_of_nonneg_left hp hxR.le, he]
  calc
    _ ≤ (4*weightedRectangle D X Y + 4*(W.card : ℝ)^2/q)/(W.card : ℝ)^2 :=
      div_le_div_of_nonneg_right hm (sq_nonneg _)
    _ = _ := by field_simp [hs.ne', hq.ne'] <;> ring

/-- Deterministic reconstruction of one tested rectangle. The population and
row comparisons concern the actual matrix, and the ranking uses one score per
column, with its two observable one-sided errors. -/
theorem reconstruct_sampled_rectangle
    (D : V → V → ℝ) (P W X Y A B : Finset V)
    (hA : A ⊆ P) (hB : B ⊆ P) (hX : X ⊆ W) (hY : Y ⊆ W) (hx : 0 < X.card)
    (g β τ q : ℝ) (hg : 0 ≤ g) (hgt : g ≤ τ) (hb : 0 < β)
    (hq : 0 < q) (hqcost : 16/q ≤ β/16)
    (hsource : WeightedRectangleTest D P g β τ)
    (hlo : 2*τ ≤ (X.card : ℝ)/W.card) (hhi : (X.card : ℝ)/W.card ≤ 1-2*τ)
    (hnear : 1-g/2 ≤ (X.card : ℝ)/W.card + (Y.card : ℝ)/W.card)
    (hsizeA : |(A.card : ℝ)/P.card - (X.card : ℝ)/W.card| ≤ g/8)
    (hsizeB : |(B.card : ℝ)/P.card - (Y.card : ℝ)/W.card| ≤ g/8)
    (f : V → ℝ) (hrank : (∑ y ∈ B ∩ W, f y) ≤ ∑ y ∈ Y, f y)
    (herr : (∑ y ∈ W, (max 0 (rectangleColumnMean D X y - 2*f y) +
      max 0 (f y - 2*rectangleColumnMean D X y))) ≤ 2*W.card/q)
    (hmin : (∑ x ∈ A ∩ W, rectangleRowMean D B P.card x) ≤
      ∑ x ∈ X, rectangleRowMean D B P.card x)
    (hrow : ∀ x ∈ X, rectangleRowMean D B P.card x ≤
      2*(∑ y ∈ B ∩ W, D x y)/W.card + β/64)
    (hpop : weightedRectangle D A B / (P.card : ℝ)^2 ≤
      2*(∑ x ∈ A ∩ W, rectangleRowMean D B P.card x)/W.card + β/64) :
    β/64 ≤ weightedRectangle D X Y / (W.card : ℝ)^2 := by
  obtain ⟨haL,haU⟩ := abs_le.mp hsizeA
  obtain ⟨hbL,_⟩ := abs_le.mp hsizeB
  have hold := hsource A hA B hB (by linarith only [haL, hlo, hgt, hg])
    (by linarith only [haU, hhi, hgt, hg]) (by linarith only [haL, hbL, hnear, hg])
  have hmag := witness_ranked_rectangle_bound D W X Y (B ∩ W) hX hY
    Finset.inter_subset_right hx q hq f hrank herr
  have hle : (X.card : ℝ) ≤ W.card := Nat.cast_le.mpr (Finset.card_le_card hX)
  have hs := (Nat.cast_pos.mpr hx : (0:ℝ) < X.card).trans_le hle
  have hsum : (∑ x ∈ X, rectangleRowMean D B P.card x) ≤
      2*weightedRectangle D X (B ∩ W)/W.card + X.card*(β/64) := by
    have h := Finset.sum_le_sum hrow
    simpa only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, weightedRectangle, mul_div_assoc] using h
  have hcharge : (X.card : ℝ)*(β/64)/W.card ≤ β/64 := by
    apply (div_le_iff₀ hs).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hle (show 0 ≤ β/64 by positivity)
  have hpop' : weightedRectangle D A B / (P.card : ℝ)^2 ≤
      4*(weightedRectangle D X (B ∩ W)/(W.card : ℝ)^2) + 3*(β/64) := by
    calc
      _ ≤ 2*(2*weightedRectangle D X (B ∩ W)/W.card + X.card*(β/64))/W.card + β/64 :=
        hpop.trans (add_le_add
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmin.trans hsum) (by norm_num : (0:ℝ) ≤ 2)) hs.le) le_rfl)
      _ = 4*(weightedRectangle D X (B ∩ W)/(W.card : ℝ)^2) +
          2*((X.card : ℝ)*(β/64)/W.card) + β/64 := by field_simp [hs.ne'] <;> ring
      _ ≤ _ := by linarith only [hcharge]
  have hq' : 4*(4/q) ≤ β/16 := by
    calc
      4*(4/q) = 16/q := by ring
      _ ≤ _ := hqcost
  linarith only [hold, hpop', hmag, hq', hb]

end

end DenseVTSpanning
