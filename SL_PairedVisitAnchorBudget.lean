module

public import SL_AnchoredLinkageBudget

@[expose] public section
namespace DenseVTSpanning

/-- The protected terminal pairs, allocated singleton vertices and balanced
leftovers of a paired layer fit the anchored linkage margin at the original
sixth-power order and cubic fault scales. The two rounding errors are charged
on the same component row as its free sample. -/
theorem paired_visit_anchor_budget {α ε r n E ell s x f cap H T residual : ℝ}
    (ha : 0 < α) (ha1 : α ≤ 1) (hr : 1 ≤ r) (hε : 0 ≤ ε)
    (eps : ε ≤ α^3/10^30) (order : 10^30/α^6 ≤ ell)
    (hE : 0 < E) (surv : n ≤ 2*E) (live : ell ≤ E) (hf : f ≤ ε*n)
    (near : |cap-(2*f+1)*ell/E| < 1) (norm : H ≤ 1+2*cap)
    (term : T ≤ 8*r*(12*H+13)+4) (leftover : residual ≤ f*ell/E+1)
    (hx : α*r/2 ≤ x) (hx1 : x ≤ 1) (share : ell/(16*r) ≤ s) :
    let anchors := 2*(T+residual)+H
    anchors ≤ (narrowSampleGain x/2)^2*s/128 ∧ s+anchors ≤ (1+narrowSampleGain x/8)*s := by
  intro anchors
  have hr0 : 0 < r := by linarith only [hr]
  have hell : 0 ≤ ell := (div_nonneg (by norm_num) (pow_nonneg ha.le 6)).trans order
  have hs := (div_nonneg hell (by positivity : (0:ℝ) ≤ 16*r)).trans share
  have fault : f ≤ 2*ε*E := by linarith only [hf,mul_le_mul_of_nonneg_left surv hε]
  have frac : f*ell/E ≤ 2*ε*ell := (div_le_iff₀ hE).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right fault hell])
  have diff : (2*f+1)*ell/E = 2*(f*ell/E)+ell/E := by ring
  have hc := (abs_lt.mp near).2
  rw [diff] at hc
  have hH : H ≤ 5+8*ε*ell := by linarith only [norm,hc,frac,(div_le_one hE).mpr live]
  have nonneg := mul_nonneg hε hell
  have charge : anchors ≤ 2000*r*(1+(8*ε)*ell) := by
    dsimp only [anchors]
    nlinarith only [term,mul_le_mul_of_nonneg_left hH hr0.le,hH,leftover,frac,hr,
      mul_le_mul_of_nonneg_right hr nonneg,nonneg]
  apply anchored_linkage_charge_from_density α x 2000 r (8*ε) ell s anchors ha hr0 hell hs hx hx1 share charge
  · have power : α^6 ≤ α^2 := by
      have h4 : α^4 ≤ 1 := pow_le_one₀ ha.le ha1
      nlinarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg α)]
    nlinarith only [(div_le_iff₀ (pow_pos ha 6)).mp order,mul_le_mul_of_nonneg_left power hell]
  · have power : α^3 ≤ α^2 := by nlinarith only [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr ha1)]
    nlinarith only [eps,power,sq_nonneg α]

end DenseVTSpanning
