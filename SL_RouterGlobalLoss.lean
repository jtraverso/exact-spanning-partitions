module

public import SL_AllocationScales

@[expose] public section
namespace DenseVTSpanning

/-- A global component length bound pays for both the component count and
one rounding unit at the cubic fault scale. The count can be the number
of components in a compatible request since their orders sum to at most n. -/
theorem count_and_unit_at_cubic_scale {α C L t n : ℝ}
    (ha : 0 < α) (ha1 : α ≤ 1) (hC : 0 ≤ C) (ht : 1 ≤ t)
    (hL : 1000000000000*(C+1)/α^6 ≤ L) (hcount : t*L ≤ n) :
    let u := α^3*n/(1000000000000*(C+1))
    t ≤ u ∧ 1 ≤ u := by
  intro u
  have ht0 : 0 ≤ t := by linarith only [ht]
  have hden : 0 < 1000000000000*(C+1) := by positivity
  have hL' := (div_le_iff₀ (pow_pos ha 6)).mp hL
  have hpow : α^6 ≤ α^3 := by
    have h3 : α^3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha.le ha1 3
    nlinarith only [mul_nonneg (pow_nonneg ha.le 3) (sub_nonneg.mpr h3)]
  have hn : 0 ≤ n := (mul_nonneg ht0 ((div_pos hden (pow_pos ha 6)).le.trans hL)).trans hcount
  have pay : t ≤ u := by
    apply (le_div_iff₀ hden).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hL' ht0,
      mul_le_mul_of_nonneg_right hcount (pow_nonneg ha.le 6),
      mul_le_mul_of_nonneg_right hpow hn]
  exact ⟨pay,ht.trans pay⟩

/-- Translate the aggregate connector and signed-demand estimates into the
actual narrow-window sampling loss after splitting q pairs. The common
unit u bounds the number of components, faults and residual incident-edge
allowance. The hypotheses also pay the half-sheet bound needed for the
paired column margins. -/
theorem router_loss_from_global_charges {α C r n m x t f c q p u h : ℝ}
    (ha : 0 < α) (ha1 : α ≤ 1) (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hm : 0 ≤ m) (hn : n ≤ 2*r*m) (hden : 7*α*r/8 ≤ x)
    (ht : t ≤ u) (hf : f ≤ u) (hc : c ≤ u) (hunit : 1 ≤ u)
    (hu : 1000000000000*(C+1)*u ≤ α^3*n)
    (hh : h ≤ t+4*f+2) (hq : q ≤ h)
    (hp : p ≤ 2*f+C*r*(t+f+1)) (hblocks : r*α ≤ 2) :
    p+q+c+1 ≤ x^2*m/100000000 ∧ 2*(f+h) ≤ m := by
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hu0 : 0 ≤ u := by linarith only [hunit]
  have hCR : 0 ≤ C*r := mul_nonneg hC hr0
  have rpay : u ≤ r*u := by nlinarith only [mul_le_mul_of_nonneg_right hr hu0]
  have hP : p ≤ 2*u+3*C*r*u := by
    nlinarith only [hp,hf,mul_le_mul_of_nonneg_left (show t+f+1 ≤ 3*u by linarith only [ht,hf,hunit]) hCR]
  have loss : p+q+c+1 ≤ 16*(C+1)*r*u := by
    nlinarith only [hP,hq,hh,hf,ht,rpay,hc,hunit,mul_nonneg hCR hu0]
  have hr3 : α^3 ≤ α^2 := by nlinarith only [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr ha1)]
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (show 0 ≤ 7*α*r/8 by positivity) hden 2) hm
  have hgeo := mul_le_mul_of_nonneg_left hn (show 0 ≤ α^3*r by positivity)
  have hcoef := mul_le_mul_of_nonneg_right hr3 (show 0 ≤ r^2*m by positivity)
  have hcost := mul_le_mul_of_nonneg_right hu hr0
  constructor
  · nlinarith only [loss,hcost,hgeo,hcoef,hs,
      mul_nonneg (sq_nonneg (α*r)) hm]
  · have hα : α^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha.le ha1 2
    have hpower : α^3*r ≤ 2 := by
      calc
        α^3*r = (r*α)*α^2 := by ring
        _ ≤ 2*1 := mul_le_mul hblocks hα (sq_nonneg _) (by norm_num)
        _ = 2 := by ring
    have cap := mul_le_mul_of_nonneg_right hpower hm
    have geom := mul_le_mul_of_nonneg_left hn (pow_nonneg ha.le 3)
    nlinarith only [hf,hh,ht,hunit,hu,cap,geom,mul_nonneg hC hu0,hm]

end DenseVTSpanning
