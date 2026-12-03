module

public import Mathlib

@[expose] public section
namespace DenseVTSpanning

noncomputable section

/-- A uniform inverse-sixth order pays the full local spanning-linkage
threshold when gain, degree and degree cap scale linearly and the rectangle
density scales quadratically. The logarithm contributes at most a linear
inverse factor uniformly down to density zero. -/
theorem sixth_order_pays_local_linkage (G B D A : ℝ)
    (hG : 0 < G) (hB : 0 < B) (hD : 0 < D) (hA : 0 < A) :
    ∃ H : ℝ, 0 < H ∧ ∀ (x a : ℝ) (m : ℕ), 0 < x → x ≤ 1 → a ≤ A*x →
      H ≤ x^6*m →
      256*1000000000*(a/(B*x^2) + Real.log (2/((D*x)*(B*x^2)*(G*x)))) ≤
        (D*x)^2*(G*x)^3*m := by
  let C := max (Real.log (2/(D*B*G))) 0
  let H := (256*1000000000*(A/B+C+4))/(D^2*G^3)
  have hC : 0 ≤ C := le_max_right _ _
  have hden : 0 < D^2*G^3 := by positivity
  have hr : 0 < A/B := div_pos hA hB
  have hH : 0 < H := div_pos (by nlinarith only [hC,hr]) hden
  refine ⟨H, hH, ?_⟩
  intro x a m hx hx1 ha hm
  have hx2 : 0 < B*x^2 := by positivity
  have compare : a/(B*x^2)*x ≤ A/B := by
    apply (le_div_iff₀ hB).mpr
    have e : (a/(B*x^2)*x)*B = a/x := by field_simp [hx.ne',hB.ne'] <;> ring
    rw [e]
    exact (div_le_iff₀ hx).mpr ha
  have logeq : Real.log (2/((D*x)*(B*x^2)*(G*x))) =
      Real.log (2/(D*B*G)) + 4*Real.log (1/x) := by
    have h : 2/((D*x)*(B*x^2)*(G*x)) = (2/(D*B*G))*(1/x)^4 := by
      field_simp [hx.ne',hD.ne',hB.ne',hG.ne'] <;> ring
    rw [h,Real.log_mul (by positivity) (by positivity),Real.log_pow] <;> norm_num
  have hsmall : x*Real.log (1/x) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (one_div_pos.mpr hx)) hx.le
    have he : x*(1/x-1) = 1-x := by field_simp [hx.ne'] <;> ring
    linarith only [hh,he,hx]
  have lC : Real.log (2/(D*B*G)) ≤ C := le_max_left _ _
  have hlog : Real.log (2/((D*x)*(B*x^2)*(G*x)))*x ≤ C+4 := by
    rw [logeq]
    nlinarith only [mul_le_mul_of_nonneg_right lC hx.le,
      mul_le_mul_of_nonneg_left hx1 hC,hsmall]
  have budget : 256*1000000000*(A/B+C+4) ≤ (x^6*m)*(D^2*G^3) :=
    (div_le_iff₀ hden).mp hm
  apply (le_of_not_gt ?_)
  intro bad
  have hc := mul_lt_mul_of_pos_right bad hx
  nlinarith only [budget,compare,hlog,hc]

end
end DenseVTSpanning
