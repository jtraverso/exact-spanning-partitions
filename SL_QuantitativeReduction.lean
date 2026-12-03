module

public import SL_Subdivision

@[expose] public section

namespace DenseVTSpanning

/-- The constructive part of the quantitative target, with just the path and
cycle router on its fixed partition. -/
def QuantitativeRoutes : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
    ∃ L N : ℕ, 3 ≤ L ∧ (L : ℝ) * α ^ 6 ≤ C ∧ (N : ℝ) * α ^ 6 ≤ C ∧
      ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host α G →
        ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α c G P ∧
          RoutesAt (c * α ^ 3) L G P

private theorem routes_mono {n L M : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    {e d : ℝ} (hd : d ≤ e) (hL : L ≤ M) (hr : RoutesAt e L G P) :
    RoutesAt d M G P := by
  intro F J hb k R hc
  obtain ⟨hj, jc, hlocal, hcost⟩ := hb
  exact hr F J ⟨hj, jc, hlocal, hcost.trans
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n))⟩ k R (compatible_lower_order hL hc)

private theorem truncatedCuts_mono {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    {a c d : ℝ} (ha : 0 ≤ a) (hd : d ≤ c) (ht : TruncatedCuts a c G P) :
    TruncatedCuts a d G P := by
  classical
  intro x S
  dsimp only
  intro hS
  refine le_trans ?_ (ht x S hS)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd ha) (Nat.cast_nonneg n)) (Nat.cast_nonneg _)

/-- Increasing the request order just enough to reserve all incidences still
costs only a constant in the exponent-six estimate. -/
theorem incidence_ceiling_cost {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) :
    (⌈4 / α⌉₊ : ℝ) * α^6 ≤ 5 := by
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 4 / α by positivity)
  have h5 : α^5 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le ha1 5
  have h6 : α^6 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le ha1 6
  calc
    _ ≤ (4/α+1)*α^6 := mul_le_mul_of_nonneg_right hceil.le (pow_nonneg ha.le 6)
    _ = 4*α^5 + α^6 := by field_simp [ne_of_gt ha] <;> ring
    _ ≤ 5 := by linarith

/-- The quantitative subdivision conclusion introduces no new exponent or
partition choice beyond the quantitative path and cycle routing theorem. -/
theorem e18Upper_iff_quantitativeRoutes : E18Upper ↔ QuantitativeRoutes := by
  constructor
  · rintro ⟨C,c,hC,hc,h⟩
    refine ⟨C,c,hC,hc,?_⟩
    intro a ha ha2
    obtain ⟨L,N,hL,hLC,hNC,hs⟩ := h a ha ha2
    refine ⟨L,N,hL,hLC,hNC,?_⟩
    intro n G hn hh
    obtain ⟨P,hP,hcut,hr,_⟩ := hs n G hn hh
    exact ⟨P,hP,hcut,hr⟩
  · rintro ⟨C,c,hC,hc,h⟩
    let d := min c (1/2 : ℝ)
    have hd : 0 < d := lt_min hc (by norm_num)
    have hdc : d ≤ c := min_le_left _ _
    have hd2 : d ≤ 1/2 := min_le_right _ _
    refine ⟨max C 5, d, hC.trans_le (le_max_left _ _), hd, ?_⟩
    intro a ha ha2
    obtain ⟨L,N,hL,hLC,hNC,hs⟩ := h a ha ha2
    let M := max L ⌈4 / a⌉₊
    have hLM : L ≤ M := le_max_left _ _
    have ha1 : a ≤ 1 := by linarith
    have ha3 : a^3 ≤ a := by
      have h2 : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le ha1 2
      nlinarith only [mul_le_mul_of_nonneg_right h2 ha.le]
    have hdens : d*a^3 ≤ a/2 := by
      calc
        _ ≤ (1/2 : ℝ)*a^3 := mul_le_mul_of_nonneg_right hd2 (pow_nonneg ha.le 3)
        _ ≤ a/2 := by linarith
    have he := mul_le_mul_of_nonneg_right hdc (pow_nonneg ha.le 3)
    have hM : (M : ℝ)*a^6 ≤ max C 5 := by
      by_cases hmax : L ≤ ⌈4 / a⌉₊
      · simpa [M, max_eq_right hmax] using (incidence_ceiling_cost ha ha1).trans (le_max_right C 5)
      · simpa [M, max_eq_left (le_of_not_ge hmax)] using hLC.trans (le_max_left C 5)
    refine ⟨M,N,hL.trans hLM,hM,hNC.trans (le_max_left _ _),?_⟩
    intro n G hn hh
    obtain ⟨P,hP,ht,hr⟩ := hs n G hn hh
    exact ⟨P,hP,truncatedCuts_mono ha.le hdc ht,routes_mono he hLM hr,
      subdivisionsAt_of_routesAt hh ha he hdens (hL.trans hLM) hLM
        (incidence_order_ceiling ha L) hr⟩

end DenseVTSpanning
