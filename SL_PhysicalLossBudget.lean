module

public import SL_CoreRectangleParameters

@[expose] public section
namespace DenseVTSpanning

/-- A single additive loss controls Hall, the available degree on both
sides, and the fraction of a matched pool retained for sampling. Here p
bounds the protected and removed vertices and c bounds the incident faults. -/
theorem physical_loss_budget {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (p c : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hloss : p+c+1 ≤ ((k:ℝ)/m)^2*m/100000) :
    let g := coreRectangleGain k m
    let β := coreRectangleMass k m
    let τ := coreRectangleWindow k m
    2*p ≤ g*m/4 ∧ 2*(2*p+c+1) ≤ k ∧ (c+1)*m ≤ β*m^2/2 ∧
      2*τ*m+p+c+1 ≤ k ∧ p^2 < (β/2)*m^2 ∧ 2*p < m := by
  let x := (k:ℝ)/m
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (hk.trans_le hkm)
  have hx : 0 < x := div_pos (Nat.cast_pos.mpr hk) hm
  have h1 : x ≤ 1 := (div_le_one hm).mpr (Nat.cast_le.mpr hkm)
  have hxm : x*m = (k:ℝ) := div_mul_cancel₀ _ hm.ne'
  have hxx : x^2 ≤ x := by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr h1)]
  have scale := mul_le_mul_of_nonneg_right hxx hm.le
  change p+c+1 ≤ x^2*m/100000 at hloss
  have hw : coreRectangleWindow k m = x/16 := by unfold coreRectangleWindow x; ring
  have hg : coreRectangleGain k m = x/2560 := by rw [coreRectangleGain,hw]; ring
  have hb : coreRectangleMass k m = x^2/5120 := by rw [coreRectangleMass,hw]; ring
  dsimp only
  rw [hw,hg,hb]
  have small : p+c+1 ≤ x*m/100000 := by linarith only [hloss,scale]
  have xpos := mul_pos hx hm
  have pm : p < x*m/1000 := by linarith only [small,hc,xpos]
  have psq := sq_lt_sq' (by linarith only [hp,xpos] : -(x*m/1000) < p) pm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [small,hc,xpos]
  · linarith only [small,hc,hxm,xpos]
  · have h := mul_le_mul_of_nonneg_right (show c+1 ≤ x^2*m/100000 by linarith only [hp,hloss]) hm.le
    nlinarith only [h,sq_nonneg (x*(m:ℝ))]
  · linarith only [small,hxm,xpos]
  · nlinarith only [psq,sq_nonneg (x*(m:ℝ))]
  · have h := mul_le_mul_of_nonneg_right h1 hm.le
    linarith only [small,hc,h,hm]

/-- The loss budget is uniform over physical sheets. A global allowance of
order α³rn for removals and incident faults fits every sheet of size
at least n/(2r) and local density at least 7αr/8. -/
theorem global_budget_pays_physical_loss {α p c : ℝ} {n r m k : ℕ}
    (ha : 0 < α) (ha1 : α ≤ 1) (hm : 0 < m) (hn : n ≤ 2*r*m)
    (hden : 7*α*r/8 ≤ (k:ℝ)/m)
    (hglobal : p+c+1 ≤ α^3*r*n/400000) :
    p+c+1 ≤ ((k:ℝ)/m)^2*m/100000 := by
  have hx : 0 ≤ 7*α*r/8 := by positivity
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hden 2) (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have hnR : (n:ℝ) ≤ 2*(r:ℝ)*m := by exact_mod_cast hn
  have hα : α^3 ≤ α^2 := by nlinarith only [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr ha1)]
  have h₁ := mul_le_mul_of_nonneg_left hnR (show 0 ≤ α^3*(r:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hα (show 0 ≤ (r:ℝ)^2*m by positivity)
  nlinarith only [hglobal,h₁,h₂,hsq,mul_nonneg (sq_nonneg (α*(r:ℝ))) (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end DenseVTSpanning
