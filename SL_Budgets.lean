module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! Uniform numerical estimates for exact-size routing. The constants in the
rectangle, degree, absorption and sampling premises are inputs to this module. -/

public section

namespace DenseVTSpanning

/-- A logarithmic term with a fixed-power argument costs at most one inverse
power of the local density, uniformly up to density parameter two. -/
theorem logDensityRatioLe {D x : ℝ} (k : ℕ) (hD : 0 < D) (hx : 0 < x)
    (hx₂ : x ≤ 2) :
    Real.log (D / x ^ k) ≤ (2 * D + (k : ℝ)) / x := by
  have hlogD : Real.log D ≤ (2 * D) / x := by
    apply le_trans ((Real.log_le_sub_one_of_pos hD).trans (by linarith : D - 1 ≤ D))
    apply (le_div_iff₀ hx).2
    nlinarith only [mul_nonneg hD.le (sub_nonneg.mpr hx₂)]
  have hlogx : -Real.log x ≤ x⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    linarith
  have hk := mul_le_mul_of_nonneg_left hlogx (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  rw [Real.log_div hD.ne' (pow_ne_zero _ hx.ne'), Real.log_pow]
  calc
    Real.log D - (k : ℝ) * Real.log x ≤ 2 * D / x + (k : ℝ) * x⁻¹ := by
      linarith only [hlogD, hk]
    _ = _ := by rw [add_div, div_eq_mul_inv (k : ℝ) x]

/-- Absorber threshold for gamma=cy*x, gain=cg*x, mass=cb*x² and
maximum degree coefficient ca*x. The displayed constant is independent of x. -/
theorem adaptiveRouterDensityBound {x C cy cg cb ca : ℝ}
    (hx : 0 < x) (hx₂ : x ≤ 2) (hC : 0 ≤ C) (hy : 0 < cy)
    (hg : 0 < cg) (hb : 0 < cb) :
    C / ((cy * x)^2 * (cg * x)^3) *
        (ca * x / (cb * x^2) + Real.log (2 / ((cy*x) * (cb*x^2) * (cg*x)))) ≤
      (C / (cy^2 * cg^3) * (ca / cb + 2 * (2 / (cy*cb*cg)) + 4)) / x^6 := by
  let D : ℝ := 2 / (cy * cb * cg)
  have hD : 0 < D := by dsimp [D]; positivity
  have harg : 2 / ((cy*x) * (cb*x^2) * (cg*x)) = D / x^4 := by
    dsimp [D]; field_simp [hx.ne', hy.ne', hg.ne', hb.ne'] <;> ring
  have hlog := logDensityRatioLe 4 hD hx hx₂
  have hfactor : 0 ≤ C / ((cy*x)^2 * (cg*x)^3) := by positivity
  rw [harg]
  calc
    _ ≤ C / ((cy*x)^2 * (cg*x)^3) *
        (ca*x / (cb*x^2) + (2*D+4)/x) := by
      apply mul_le_mul_of_nonneg_left _ hfactor
      exact add_le_add le_rfl (by simpa using hlog)
    _ = _ := by
      dsimp [D]; field_simp [hx.ne', hy.ne', hg.ne', hb.ne'] <;> ring

/-- The sample cost with gain cg*x, mass cb*x² and min(gain²,mass)=gain².
The power-six bound is common to sampling and the local router. -/
theorem relativeSamplerDensityBound {x C cg cb : ℝ} (hx : 0 < x) (hx₂ : x ≤ 2)
    (hC : 0 ≤ C) (hg : 0 < cg) (hb : 0 < cb)
    (hmin : (cg*x)^2 ≤ cb*x^2) :
    C * Real.log (2 / ((cb*x^2)*(cg*x))) /
        ((cb*x^2) * min ((cg*x)^2) (cb*x^2)) ≤
      (2*C*(2*(2/(cb*cg))+3)/(cb*cg^2)) / x^6 := by
  let D : ℝ := 2 / (cb*cg)
  have hD : 0 < D := by dsimp [D]; positivity
  have harg : 2 / ((cb*x^2)*(cg*x)) = D / x^3 := by
    dsimp [D]; field_simp [hx.ne', hg.ne', hb.ne'] <;> ring
  have hlog : Real.log (D / x^3) ≤ (2*D+3)/x := by
    simpa using logDensityRatioLe 3 hD hx hx₂
  have hprod : 0 ≤ C * (2*D+3) := by positivity
  rw [min_eq_left hmin, harg]
  calc
    _ ≤ C * ((2*D+3)/x) / ((cb*x^2)*(cg*x)^2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC) (by positivity)
    _ = (C*(2*D+3)*x)/((cb*cg^2)*x^6) := by
      field_simp [hx.ne', hg.ne', hb.ne'] <;> ring
    _ ≤ (C*(2*D+3)*2)/((cb*cg^2)*x^6) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx₂ hprod) (by positivity)
    _ = _ := by
      dsimp [D]; field_simp [hx.ne', hg.ne', hb.ne'] <;> ring

/-- One global length bound simultaneously pays a power-six local threshold
and the loss of 16r between a component order and its free-pool group size. -/
theorem componentOrderPaysLocalBudget {a r K ell : ℝ} (ha : 0 < a)
    (hr : 1 ≤ r) (hK : 0 ≤ K) (hell : 16*K/a^6 ≤ ell) :
    K / (a*r)^6 ≤ ell/(16*r) := by
  have hr₀ : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr₆ : r ≤ r^6 := by
    have hs : 0 ≤ r^5+r^4+r^3+r^2+r := by positivity
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hs]
  have he₀ : 0 ≤ ell := le_trans (by positivity : 0 ≤ 16*K/a^6) hell
  have he := (div_le_iff₀ (pow_pos ha 6)).1 hell
  apply (div_le_div_iff₀ (pow_pos (mul_pos ha hr₀) 6) (by positivity)).2
  calc
    K * (16*r) = (16*K)*r := by ring
    _ ≤ (ell*a^6)*r := mul_le_mul_of_nonneg_right he hr₀.le
    _ ≤ (ell*a^6)*r^6 := mul_le_mul_of_nonneg_left hr₆ (by positivity)
    _ = ell*(a*r)^6 := by ring

/-- The cubic global allowance simultaneously pays local requests and excluded
vertices (quadratic r loss), core edge faults (linear r loss), and forbidden
connector choices (cubic r loss). Take t to be the relevant sum of fractions. -/
theorem splitBudgetScales {a r c t : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hr : 1 ≤ r) (hcap : a*r ≤ 2) (hc : 0 ≤ c) (ht : t ≤ c*a^3) :
    r^2*t ≤ c*(a*r)^2 ∧ r*t ≤ c*(a*r)^2 ∧ r^3*t ≤ 8*c := by
  have hr₀ : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ha₃ : a^3 ≤ a^2 := by
    nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha₁)]
  have hr₂ : r ≤ r^2 := by
    nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr hr)]
  have ht₂ := ht.trans (mul_le_mul_of_nonneg_left ha₃ hc)
  constructor
  · calc
      _ ≤ r^2*(c*a^2) := mul_le_mul_of_nonneg_left ht₂ (sq_nonneg r)
      _ = _ := by ring
  constructor
  · calc
      _ ≤ r*(c*a^2) := mul_le_mul_of_nonneg_left ht₂ hr₀.le
      _ ≤ r^2*(c*a^2) := mul_le_mul_of_nonneg_right hr₂ (by positivity)
      _ = _ := by ring
  · have hp : (a*r)^3 ≤ (2:ℝ)^3 := pow_le_pow_left₀ (mul_nonneg ha.le hr₀.le) hcap 3
    calc
      _ ≤ r^3*(c*a^3) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = c*(a*r)^3 := by ring
      _ ≤ c*(2:ℝ)^3 := mul_le_mul_of_nonneg_left hp hc
      _ = _ := by ring

/-- Global k of order a³n fits the per-block budget c*(ar)² times ambient
side scale n/r even when each block receives r requests per global pair. -/
theorem localRequestCapacity {a r c n k : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hr : 0 < r) (hc : 0 ≤ c) (hn : 0 ≤ n) (hk : k ≤ c*a^3*n) :
    r*k ≤ c*(a*r)^2*(n/r) := by
  have ha₃ : a^3 ≤ a^2 := by
    nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha₁)]
  have hk₂ := hk.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha₃ hc) hn)
  calc
    _ ≤ r*(c*a^2*n) := mul_le_mul_of_nonneg_left hk₂ hr.le
    _ = _ := by field_simp [hr.ne'] <;> ring

/-- The rounding fractions 1/L and 1/n can each be absorbed into a cubic
fault budget by increasing the absolute constant in the order threshold. -/
theorem inverseOrderBudget {a c L : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hc : 0 < c) (hL : 1/(c*a^6) ≤ L) : 1/L ≤ c*a^3 := by
  have hpos : 0 < c*a^6 := by positivity
  have hLpos : 0 < L := lt_of_lt_of_le (one_div_pos.mpr hpos) hL
  have h₁ : 1 ≤ L*(c*a^6) := (div_le_iff₀ hpos).1 hL
  have h₃ : a^3 ≤ (1:ℝ)^3 := pow_le_pow_left₀ ha.le ha₁ 3
  have h₃' : a^3 ≤ 1 := by simpa using h₃
  have h₆ : a^6 ≤ a^3 := by
    nlinarith only [mul_nonneg (pow_nonneg ha.le 3) (sub_nonneg.mpr h₃')]
  apply (div_le_iff₀ hLpos).2
  calc
    (1:ℝ) ≤ L*(c*a^6) := h₁
    _ ≤ L*(c*a^3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₆ hc.le) hLpos.le
    _ = c*a^3*L := by ring

end DenseVTSpanning
