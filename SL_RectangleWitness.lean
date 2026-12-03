module

public import Mathlib

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators Classical

noncomputable section

variable {X Y : Type*} [Fintype X] [Nonempty X]

def witnessColumnMean (D : X → Y → ℝ) (y : Y) : ℝ :=
  (∑ x, D x y) / Fintype.card X

def witnessSampleMean {q : ℕ} (D : X → Y → ℝ) (t : Fin q → X) (y : Y) : ℝ :=
  (∑ i, D (t i) y) / q

private def deviation {q : ℕ} (D : X → Y → ℝ) (t : Fin q → X) (y : Y) : ℝ :=
  ∑ i, (D (t i) y - witnessColumnMean D y)

private theorem column_sum (D : X → Y → ℝ) (y : Y) :
    (∑ x, D x y) = (Fintype.card X : ℝ) * witnessColumnMean D y := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card X ≠ 0)
  unfold witnessColumnMean
  field_simp [hn] <;> ring

/-- The conditional second moment after adding one independent uniform row.
The average increase in normalized squared deviation is at most one per column. -/
private theorem one_row_second_moment (D : X → Y → ℝ) (y : Y) (c : ℝ)
    (h0 : ∀ x, 0 ≤ D x y) (h1 : ∀ x, D x y ≤ 1) :
    (∑ x, (c + (D x y - witnessColumnMean D y))^2 / witnessColumnMean D y) ≤
      (Fintype.card X : ℝ) * (c^2 / witnessColumnMean D y + 1) := by
  let p := witnessColumnMean D y
  let n := (Fintype.card X : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hp : 0 ≤ p := div_nonneg (Finset.sum_nonneg (fun x _ => h0 x)) hn
  change (∑ x, (c + (D x y - p))^2 / p) ≤ n * (c^2 / p + 1)
  rcases hp.eq_or_lt with hz | hpos
  · rw [← hz]
    simp [hn]
  have hs : (∑ x, D x y) = n * p := column_sum D y
  have hsq (x : X) : (c + (D x y - p))^2 ≤ (c-p)^2 + (2*(c-p)+1)*D x y := by
    nlinarith only [mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x))]
  have hsum : (∑ x, (c + (D x y - p))^2) ≤ n*c^2 + n*p := by
    calc
      _ ≤ ∑ x, ((c-p)^2 + (2*(c-p)+1)*D x y) := Finset.sum_le_sum (fun x _ => hsq x)
      _ = n*(c-p)^2 + (2*(c-p)+1)*(n*p) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
        simp [n, nsmul_eq_mul]
      _ ≤ _ := by nlinarith only [mul_nonneg hn (sq_nonneg p)]
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hpos).2
  calc
    _ ≤ n*c^2 + n*p := hsum
    _ = _ := by field_simp [hpos.ne'] <;> ring

private theorem exists_next_row (D : X → Y → ℝ) (W : Finset Y) (c : Y → ℝ)
    (h0 : ∀ x y, 0 ≤ D x y) (h1 : ∀ x y, D x y ≤ 1) :
    ∃ x, (∑ y ∈ W, (c y + (D x y - witnessColumnMean D y))^2 / witnessColumnMean D y) ≤
      (∑ y ∈ W, (c y)^2 / witnessColumnMean D y) + W.card := by
  let score (x : X) := ∑ y ∈ W, (c y + (D x y - witnessColumnMean D y))^2 / witnessColumnMean D y
  let cost := (∑ y ∈ W, (c y)^2 / witnessColumnMean D y) + (W.card : ℝ)
  have htotal : (∑ x, score x) ≤ (Fintype.card X : ℝ) * cost := by
    unfold score
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ y ∈ W, (Fintype.card X : ℝ) * ((c y)^2 / witnessColumnMean D y + 1) :=
        Finset.sum_le_sum (fun y _ => one_row_second_moment D y (c y) (fun x => h0 x y) (fun x => h1 x y))
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp [cost]
  change ∃ x, score x ≤ cost
  by_contra! h
  have hstrict : (∑ _x : X, cost) < ∑ x, score x :=
    Finset.sum_lt_sum (fun x _ => (h x).le)
      ⟨Classical.choice (inferInstance : Nonempty X), Finset.mem_univ _, h _⟩
  have hh : (Fintype.card X : ℝ) * cost < ∑ x, score x := by
    simpa [nsmul_eq_mul] using hstrict
  exact (not_lt_of_ge htotal) hh

private theorem centered_tuple_exists (D : X → Y → ℝ) (W : Finset Y)
    (h0 : ∀ x y, 0 ≤ D x y) (h1 : ∀ x y, D x y ≤ 1) (q : ℕ) :
    ∃ t : Fin q → X, (∑ y ∈ W, (deviation D t y)^2 / witnessColumnMean D y) ≤
      (q : ℝ) * W.card := by
  induction q with
  | zero =>
    exact ⟨Fin.elim0, by simp [deviation]⟩
  | succ q ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨x,hx⟩ := exists_next_row D W (deviation D t) h0 h1
    refine ⟨Fin.cons x t, ?_⟩
    have he (y : Y) : deviation D (Fin.cons x t) y =
        deviation D t y + (D x y - witnessColumnMean D y) := by
      unfold deviation
      rw [Fin.sum_univ_succ]
      simp [add_comm]
    simp_rw [he]
    push_cast
    linarith only [hx,ht]

private theorem both_errors_le (f p : ℝ) (hp : 0 < p) :
    max (f-2*p) 0 + max (p-2*f) 0 ≤ 2*((f-p)^2 / p) := by
  have hn : 0 ≤ (f-p)^2 / p := div_nonneg (sq_nonneg _) hp.le
  have hplus : max (f-2*p) 0 ≤ (f-p)^2 / p :=
    max_le ((le_div_iff₀ hp).2 (by nlinarith only [sq_nonneg (2*f-3*p), sq_nonneg p])) hn
  have hminus : max (p-2*f) 0 ≤ (f-p)^2 / p :=
    max_le ((le_div_iff₀ hp).2 (by nlinarith only [sq_nonneg f])) hn
  linarith only [hplus,hminus]

/-- There is a tuple of q rows, repetitions allowed, for which the two
one-sided empirical errors have combined mass at most twice |W|/q. -/
theorem weighted_rectangle_witness (D : X → Y → ℝ) (W : Finset Y)
    (h0 : ∀ x y, 0 ≤ D x y) (h1 : ∀ x y, D x y ≤ 1) (q : ℕ) (hq : 0 < q) :
    ∃ t : Fin q → X, (∑ y ∈ W,
        (max (witnessSampleMean D t y - 2*witnessColumnMean D y) 0 +
         max (witnessColumnMean D y - 2*witnessSampleMean D t y) 0)) ≤
      2*(W.card : ℝ)/q := by
  obtain ⟨t,ht⟩ := centered_tuple_exists D W h0 h1 q
  refine ⟨t, ?_⟩
  let f := witnessSampleMean D t
  let p := witnessColumnMean D
  let err (y : Y) := max (f y - 2*p y) 0 + max (p y - 2*f y) 0
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hdev (y : Y) : deviation D t y = (q:ℝ)*(f y-p y) := by
    unfold deviation
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [f, witnessSampleMean, p]
    field_simp [hqr.ne'] <;> ring
  have point (y : Y) : (q:ℝ)^2 * err y ≤ 2*((deviation D t y)^2 / p y) := by
    have hp : 0 ≤ p y := div_nonneg (Finset.sum_nonneg (fun x _ => h0 x y)) (Nat.cast_nonneg _)
    rcases hp.eq_or_lt with hz | hpos
    · have hsum : (∑ x, D x y) = 0 := by
        calc _ = (Fintype.card X : ℝ) * p y := column_sum D y
             _ = _ := by rw [← hz, mul_zero]
      have hzero (x : X) : D x y = 0 := by
        have hle : D x y ≤ ∑ x, D x y :=
          Finset.single_le_sum (fun v _ => h0 v y) (Finset.mem_univ x)
        linarith only [hsum, hle, h0 x y]
      have hf : f y = 0 := by simp [f, witnessSampleMean, hzero]
      simp [err, hf, ← hz]
    · calc
        _ ≤ (q:ℝ)^2 * (2*((f y-p y)^2 / p y)) :=
          mul_le_mul_of_nonneg_left (both_errors_le _ _ hpos) (sq_nonneg _)
        _ = _ := by rw [hdev]; ring
  have hall := Finset.sum_le_sum (s := W) (fun y _ => point y)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hall
  change (∑ y ∈ W, err y) ≤ 2*(W.card:ℝ)/q
  apply (le_div_iff₀ hqr).mpr
  by_contra! hn
  have hgt := mul_lt_mul_of_pos_right hn hqr
  change (∑ y ∈ W, (deviation D t y)^2 / p y) ≤ (q:ℝ)*W.card at ht
  linarith only [hall, ht, hgt]

/-- Choosing columns with no greater empirical sum converts the tuple's
two error bounds into a comparison of the true column sums. -/
theorem weighted_witness_comparison {Y : Type*} (W A B : Finset Y) (hA : A ⊆ W) (hB : B ⊆ W)
    (f p : Y → ℝ) (C : ℝ)
    (herr : (∑ y ∈ W, (max (f y-2*p y) 0 + max (p y-2*f y) 0)) ≤ C)
    (hchoose : (∑ y ∈ B, f y) ≤ ∑ y ∈ A, f y) :
    (∑ y ∈ B, p y) ≤ 4*(∑ y ∈ A, p y) + 2*C := by
  let plus (y : Y) := max (f y-2*p y) 0
  let minus (y : Y) := max (p y-2*f y) 0
  have hp (y : Y) : 0 ≤ plus y := le_max_right _ _
  have hm (y : Y) : 0 ≤ minus y := le_max_right _ _
  have h₁ : (∑ y ∈ B, p y) ≤ 2*(∑ y ∈ B, f y) + ∑ y ∈ B, minus y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun y _ => by linarith only [show p y-2*f y ≤ minus y from le_max_left _ _])
  have h₂ : (∑ y ∈ A, f y) ≤ 2*(∑ y ∈ A, p y) + ∑ y ∈ A, plus y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun y _ => by linarith only [show f y-2*p y ≤ plus y from le_max_left _ _])
  have h₃ := Finset.sum_le_sum_of_subset_of_nonneg hA (fun y _ _ => hp y)
  have h₄ := Finset.sum_le_sum_of_subset_of_nonneg hB (fun y _ _ => hm y)
  have h₅ : 0 ≤ ∑ y ∈ W, minus y := Finset.sum_nonneg (fun y _ => hm y)
  change (∑ y ∈ W, (plus y + minus y)) ≤ C at herr
  rw [Finset.sum_add_distrib] at herr
  linarith only [h₁,h₂,h₃,h₄,h₅,herr,hchoose]

end

end DenseVTSpanning
