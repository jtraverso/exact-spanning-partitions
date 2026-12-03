module

public import SL_QuantitativeReduction

@[expose] public section
namespace DenseVTSpanning

/-- Reserve room for all anchors at a cost bounded by an absolute constant in
the scaled order threshold. -/
theorem anchor_order_threshold {a C : ℝ} {L : ℕ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hlen : (L : ℝ) * a^6 ≤ C) :
    ∃ M : ℕ, L ≤ M ∧ 16 ≤ a * (M : ℝ) ∧ (M : ℝ) * a^6 ≤ max C 20 := by
  let q : ℕ := ⌈4/a⌉₊
  let M := max L (4*q)
  have hLM : L ≤ M := le_max_left _ _
  have hq : 4 ≤ a * (q : ℝ) := by
    have hh := (div_le_iff₀ ha).mp (Nat.le_ceil (4/a))
    simpa [q, mul_comm] using hh
  have hqM : 4*(q:ℝ) ≤ (M:ℝ) := by exact_mod_cast (le_max_right L (4*q))
  have hscale : 16 ≤ a * (M : ℝ) := by nlinarith only [hq, mul_le_mul_of_nonneg_left hqM ha.le]
  refine ⟨M, hLM, hscale, ?_⟩
  by_cases hl : L ≤ 4*q
  · have hcost : (q:ℝ) * a^6 ≤ 5 := incidence_ceiling_cost ha ha1
    rw [show M = 4*q from max_eq_right hl, Nat.cast_mul, Nat.cast_ofNat]
    exact (show 4 * (q:ℝ) * a^6 ≤ 20 by linarith only [hcost]).trans (le_max_right C 20)
  · simpa [M, max_eq_left (le_of_not_ge hl)] using hlen.trans (le_max_left C 20)

end DenseVTSpanning
