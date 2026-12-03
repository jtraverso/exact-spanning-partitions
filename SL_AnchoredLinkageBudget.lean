module

public import SL_SampledIndexLinkage

@[expose] public section
namespace DenseVTSpanning

noncomputable section

/-- Pay for both root restoration and prescribed pairs using the same local
charge estimate. The quadratic factor in the number of blocks cancels
between the sampled order and the lower bound on the local gain. -/
theorem anchored_linkage_charge_from_density (α x C r η ell s T : ℝ)
    (ha : 0 < α) (hr : 0 < r) (hell : 0 ≤ ell) (hs : 0 ≤ s)
    (hx : α*r/2 ≤ x) (hx1 : x ≤ 1)
    (hshare : ell/(16*r) ≤ s) (hcharge : T ≤ C*r*(1+η*ell))
    (horder : 16384*C ≤ ((1/(2*10240*32768))*α)^2*ell)
    (hη : 16384*C*η ≤ ((1/(2*10240*32768))*α)^2) :
    T ≤ (narrowSampleGain x/2)^2*s/128 ∧
      s+T ≤ (1+narrowSampleGain x/8)*s := by
  let z := (1/(2*10240*32768))*α
  let g := narrowSampleGain x
  have z0 : 0 ≤ z := by dsimp [z]; positivity
  have xr : 0 ≤ x := (by positivity : (0:ℝ) ≤ α*r/2).trans hx
  have g0 : 0 ≤ g := by dsimp [g,narrowSampleGain]; positivity
  have g1 : g ≤ 1 := by dsimp [g,narrowSampleGain]; linarith only [hx1]
  have hzr : z*r ≤ g := by dsimp [z,g,narrowSampleGain]; linarith only [hx]
  have share : ell ≤ 16*r*s := by
    have h := (div_le_iff₀ (by positivity : (0:ℝ) < 16*r)).mp hshare
    linarith only [h]
  change 16384*C ≤ z^2*ell at horder
  change 16384*C*η ≤ z^2 at hη
  have charge : 8192*T ≤ z^2*ell*r := by
    nlinarith only [hcharge,mul_le_mul_of_nonneg_right horder hr.le,
      mul_le_mul_of_nonneg_right hη (mul_nonneg hell hr.le)]
  have gain := pow_le_pow_left₀ (mul_nonneg z0 hr.le) hzr 2
  have squared : z^2*ell*r ≤ 16*g^2*s := by
    nlinarith only [mul_le_mul_of_nonneg_left share (mul_nonneg (sq_nonneg z) hr.le),
      mul_le_mul_of_nonneg_right gain hs]
  have paid : T ≤ (g/2)^2*s/128 := by nlinarith only [charge,squared]
  have small : g^2 ≤ g := by nlinarith only [mul_nonneg g0 (sub_nonneg.mpr g1)]
  exact ⟨paid,by
    change s+T ≤ (1+g/8)*s
    nlinarith only [paid,mul_le_mul_of_nonneg_right small hs,mul_nonneg g0 hs]⟩

end
end DenseVTSpanning
