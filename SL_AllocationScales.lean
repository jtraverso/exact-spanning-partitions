module

public import SL_Budgets

@[expose] public section
namespace DenseVTSpanning

/-- The per-component terminal estimate and the proportional allocation of
leftover fault mates jointly fit the one-sixteenth reservation allowance.
The two additive units cover the two integer roundings. -/
theorem reservation_charge_from_scales {C r η ε n E f ell T h : ℝ}
    (hC : 0 ≤ C) (hr : 1 ≤ r) (hε : 0 ≤ ε) (hE : 0 < E) (hsurv : n ≤ 2*E)
    (hf : f ≤ ε*n) (hell : 0 ≤ ell) (hT : T ≤ C*r*(1+h)) (hh : h ≤ 1+2*η*ell)
    (horder : 128*(C+1)*r^2 ≤ ell) (hη : 128*C*η*r^2 ≤ 1) (hsmall : 128*ε*r ≤ 1) :
    T + f*ell/E + 2 ≤ ell/(16*r) := by
  have hr0 : 0 < r := by linarith only [hr]
  have hT' : T ≤ C*r*(2+2*η*ell) :=
    hT.trans (mul_le_mul_of_nonneg_left (by linarith only [hh]) (mul_nonneg hC hr0.le))
  have hF' : f ≤ 2*ε*E := by linarith only [hf,mul_le_mul_of_nonneg_left hsurv hε]
  have hR : f*ell/E ≤ 2*ε*ell := by
    apply (div_le_iff₀ hE).mpr
    calc
      f*ell ≤ (2*ε*E)*ell := mul_le_mul_of_nonneg_right hF' hell
      _ = 2*ε*ell*E := by ring
  have hr2 : r ≤ r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hr0.le]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 16*r)).mpr
  calc
    (T+f*ell/E+2)*(16*r) ≤ (C*r*(2+2*η*ell)+2*ε*ell+2)*(16*r) :=
      mul_le_mul_of_nonneg_right (by linarith only [hT',hR]) (by positivity)
    _ ≤ ell := by
      nlinarith only [horder,hr2,mul_le_mul_of_nonneg_right hη hell,
        mul_le_mul_of_nonneg_right hsmall hell,hell]

/-- Uniform sixth-power component orders and cubic fault and demand scales
pay the three numerical premises of the reservation estimate on every
host partition satisfying its proven bound on the number of blocks. -/
theorem allocation_scales_of_density {α C r η ε ell : ℝ}
    (ha : 0 < α) (ha1 : α ≤ 1) (hC : 0 ≤ C) (hr : 1 ≤ r) (hblocks : r*α ≤ 2)
    (hη0 : 0 ≤ η) (hL : 512*(C+1)/α^6 ≤ ell)
    (hη : η ≤ α^3/(512*(C+1))) (hε : ε ≤ α^3/512) :
    128*(C+1)*r^2 ≤ ell ∧ 128*C*η*r^2 ≤ 1 ∧ 128*ε*r ≤ 1 := by
  have hr0 : 0 < r := by linarith only [hr]
  have hc : 0 < C+1 := by linarith
  have hsq : (r*α)^2 ≤ 2^2 := pow_le_pow_left₀ (mul_nonneg hr0.le ha.le) hblocks 2
  have hpow (k : ℕ) : α^k ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha.le ha1 k
  have h6 : r^2*α^6 ≤ 4 := calc
    r^2*α^6 = (r*α)^2*α^4 := by ring
    _ ≤ 2^2*1 := mul_le_mul hsq (hpow 4) (pow_nonneg ha.le _) (by norm_num)
    _ = 4 := by norm_num
  have h3 : α^3*r^2 ≤ 4 := calc
    α^3*r^2 = (r*α)^2*α := by ring
    _ ≤ 2^2*1 := mul_le_mul hsq ha1 ha.le (by norm_num)
    _ = 4 := by norm_num
  have h1 : α^3*r ≤ 2 := calc
    α^3*r = (r*α)*α^2 := by ring
    _ ≤ 2*1 := mul_le_mul hblocks (hpow 2) (sq_nonneg α) (by norm_num)
    _ = 2 := by ring
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ hL
    apply (le_div_iff₀ (pow_pos ha 6)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h6 hc.le]
  · have hη' := (le_div_iff₀ (by positivity : (0:ℝ)<512*(C+1))).mp hη
    nlinarith only [mul_le_mul_of_nonneg_right hη' (sq_nonneg r),h3,
      mul_nonneg hη0 (sq_nonneg r)]
  · have hε' := (le_div_iff₀ (by norm_num : (0:ℝ)<512)).mp hε
    nlinarith only [mul_le_mul_of_nonneg_right hε' hr0.le,h1]

end DenseVTSpanning
