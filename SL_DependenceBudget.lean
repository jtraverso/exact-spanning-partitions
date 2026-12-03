module

public import Mathlib

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators

/-- The linear retention factor dominates an exponential throughout the
half-interval used for local lemma weights. -/
private theorem exp_neg_two_le_one_sub {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1 / 2) :
    Real.exp (-(2*x)) ≤ 1 - x := by
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have hretain : 0 ≤ 1 - x := by linarith
  have hsmall : 0 ≤ 1 - 2*x := by linarith
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) hretain
  nlinarith only [he, mul_nonneg hx hsmall]

/-- Exponential reweighting absorbs the product loss over all neighbours. -/
theorem lll_product_of_neighbor_sum {I : Type*}
    (N : I → Finset I) (p x : I → ℝ) (s : I → ℕ) (κ : ℝ)
    (hw : ∀ i, x i = Real.exp (κ * (s i : ℝ) / 2) * p i)
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 1/2)
    (hsum : ∀ i, ∑ j ∈ N i, x j ≤ κ * (s i : ℝ) / 4) :
    ∀ i, p i ≤ x i * ∏ j ∈ N i, (1 - x j) := by
  intro i
  have hm : Real.exp (-(κ * (s i : ℝ) / 2)) ≤
      Real.exp (-(2 * ∑ j ∈ N i, x j)) :=
    Real.exp_le_exp.mpr (by linarith only [hsum i])
  have hp : Real.exp (-(2 * ∑ j ∈ N i, x j)) ≤ ∏ j ∈ N i, (1 - x j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun j _ => exp_neg_two_le_one_sub (hx j) (hh j))
  calc
    p i = p i * Real.exp (κ * (s i : ℝ)/2 + -(κ * (s i : ℝ)/2)) := by simp
    _ = x i * Real.exp (-(κ * (s i : ℝ)/2)) := by rw [hw i, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm.trans hp) (hx i)

private theorem overlap_charge_nonneg {P : Type*} [DecidableEq P] (S T : Finset P)
    {w : ℝ} (hw : 0 ≤ w) : 0 ≤ ∑ a ∈ S, if a ∈ T then w else 0 :=
  Finset.sum_nonneg (fun a _ => by split_ifs <;> positivity)

private theorem overlap_charge_covers {P : Type*} [DecidableEq P] (S T : Finset P)
    {w : ℝ} (hw : 0 ≤ w) {a : P} (ha : a ∈ S) (ht : a ∈ T) :
    w ≤ ∑ b ∈ S, if b ∈ T then w else 0 := by
  calc
    w = (if a ∈ T then w else 0) := by simp [ht]
    _ ≤ _ := Finset.single_le_sum (f := fun b => if b ∈ T then w else 0)
      (fun b _ => by split_ifs <;> positivity) ha

private theorem total_overlap_charge {I P : Type*} [DecidableEq P]
    (E : Finset I) (support : I → Finset P) (w : I → ℝ) (S : Finset P) (U : ℝ)
    (hload : ∀ a, (∑ j ∈ E.filter (fun j => a ∈ support j), w j) ≤ U) :
    (∑ j ∈ E, ∑ a ∈ S, if a ∈ support j then w j else 0) ≤ (S.card : ℝ) * U := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a ∈ S, U := Finset.sum_le_sum (fun a _ => by
      simpa only [Finset.sum_filter] using hload a)
    _ = _ := by simp [nsmul_eq_mul]

/-- A neighbor sharing a position or a value contributes its full weight
at least once when summing per-position and per-value loads. -/
theorem support_overlap_weight_bound {I P V : Type*} [DecidableEq P] [DecidableEq V]
    (E D : Finset I) (pos : I → Finset P) (val : I → Finset V) (w : I → ℝ)
    (X : Finset P) (Y : Finset V) (s : ℕ) (U : ℝ)
    (hD : D ⊆ E) (hw : ∀ j, 0 ≤ w j) (hU : 0 ≤ U)
    (hX : X.card ≤ s) (hY : Y.card ≤ s)
    (hcover : ∀ j ∈ D, (∃ a ∈ X, a ∈ pos j) ∨ (∃ b ∈ Y, b ∈ val j))
    (hpos : ∀ a, (∑ j ∈ E.filter (fun j => a ∈ pos j), w j) ≤ U)
    (hval : ∀ b, (∑ j ∈ E.filter (fun j => b ∈ val j), w j) ≤ U) :
    ∑ j ∈ D, w j ≤ 2 * (s : ℝ) * U := by
  let Pcharge (j : I) := ∑ a ∈ X, if a ∈ pos j then w j else 0
  let Vcharge (j : I) := ∑ b ∈ Y, if b ∈ val j then w j else 0
  have hp0 (j : I) : 0 ≤ Pcharge j := overlap_charge_nonneg X (pos j) (hw j)
  have hv0 (j : I) : 0 ≤ Vcharge j := overlap_charge_nonneg Y (val j) (hw j)
  have hcount (j : I) (hj : j ∈ D) : w j ≤ Pcharge j + Vcharge j := by
    rcases hcover j hj with ⟨a,ha,ht⟩ | ⟨b,hb,ht⟩
    · have h : w j ≤ Pcharge j := overlap_charge_covers X (pos j) (hw j) ha ht
      linarith only [h, hv0 j]
    · have h : w j ≤ Vcharge j := overlap_charge_covers Y (val j) (hw j) hb ht
      linarith only [h, hp0 j]
  have hpx := total_overlap_charge E pos w X U hpos
  have hvy := total_overlap_charge E val w Y U hval
  have hcX := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hX : (X.card : ℝ) ≤ s) hU
  have hcY := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hY : (Y.card : ℝ) ≤ s) hU
  calc
    ∑ j ∈ D, w j ≤ ∑ j ∈ D, (Pcharge j + Vcharge j) := Finset.sum_le_sum hcount
    _ ≤ ∑ j ∈ E, (Pcharge j + Vcharge j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hD (fun j _ _ => add_nonneg (hp0 j) (hv0 j))
    _ = (∑ j ∈ E, Pcharge j) + (∑ j ∈ E, Vcharge j) := Finset.sum_add_distrib
    _ ≤ (X.card : ℝ) * U + (Y.card : ℝ) * U := add_le_add hpx hvy
    _ ≤ _ := by linarith only [hcX, hcY]

/-- Position and value budgets of κ/8 suffice for all the asymmetric local
lemma product inequalities, including events of support size zero. -/
theorem lll_product_of_support_loads {I P V : Type*} [DecidableEq P] [DecidableEq V]
    (E : Finset I) (N : I → Finset I) (pos : I → Finset P) (val : I → Finset V)
    (p x : I → ℝ) (s : I → ℕ) (κ U : ℝ)
    (hsub : ∀ i, N i ⊆ E) (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 1/2)
    (hw : ∀ i, x i = Real.exp (κ * (s i : ℝ) / 2) * p i)
    (hU : 0 ≤ U) (hsmall : U ≤ κ/8)
    (hX : ∀ i, (pos i).card ≤ s i) (hY : ∀ i, (val i).card ≤ s i)
    (hcover : ∀ i j, j ∈ N i →
      (∃ a ∈ pos i, a ∈ pos j) ∨ (∃ b ∈ val i, b ∈ val j))
    (hpos : ∀ a, (∑ j ∈ E.filter (fun j => a ∈ pos j), x j) ≤ U)
    (hval : ∀ b, (∑ j ∈ E.filter (fun j => b ∈ val j), x j) ≤ U) :
    ∀ i, p i ≤ x i * ∏ j ∈ N i, (1 - x j) := by
  apply lll_product_of_neighbor_sum N p x s κ hw hx hh
  intro i
  have ht := support_overlap_weight_bound E (N i) pos val x (pos i) (val i) (s i) U
    (hsub i) hx hU (hX i) (hY i) (hcover i) hpos hval
  have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 2*(s i : ℝ) by positivity)
  linarith only [ht, hmul]

end DenseVTSpanning
