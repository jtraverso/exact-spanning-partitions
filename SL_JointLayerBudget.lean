module

public import SL_JointLayerGood
public import SL_SamplingBudget

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

/-- The two rectangle tails and the two-direction degree tail share one
exponential rate. The number of anchors may grow linearly in the group size. -/
theorem joint_layer_exponential_budget (s A q : ℕ) (g β a κ C : ℝ)
    (hs : 0 < s) (hκ : 0 < κ) (hC : 0 ≤ C) (hA : (A : ℝ) ≤ C*s)
    (hg : 2*κ ≤ g^2/2048) (hb : 2*κ ≤ β/256) (ha : 2*κ ≤ a^2/128)
    (hlog : Real.log (16+4*C) + ((q+2 : ℕ) : ℝ) * Real.log (4*((q+2 : ℕ) : ℝ)/(2*κ)) ≤
      2*κ*s/4) : jointLayerFailureBound s A q g β a ≤ Real.exp (-(κ*s)) := by
  let t := (s : ℝ)
  let D := q+2
  let e := Real.exp (-(2*κ*t))
  have ht : 0 < t := Nat.cast_pos.mpr hs
  have ht1 : (1:ℝ) ≤ t := by
    change (1:ℝ) ≤ (s:ℝ)
    exact_mod_cast (show 1 ≤ s from hs)
  have hpow : t ≤ t^D := by
    change t ≤ t^(q+1+1)
    rw [pow_succ]
    exact le_mul_of_one_le_left ht.le (one_le_pow₀ ht1)
  have hga : Real.exp (-t*g^2/2048) ≤ e := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hg ht.le]
  have hbe : Real.exp (-t*β/256) ≤ e := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hb ht.le]
  have hae : Real.exp (-t*a^2/128) ≤ e := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right ha ht.le]
  have hc : t + A ≤ (1+C)*t^D := by
    calc
      _ ≤ t + C*t := add_le_add le_rfl hA
      _ = (1+C)*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by linarith)
  have hr : 4*Real.exp (-t*g^2/2048) + 2*Real.exp (-t*β/256) ≤ 6*e := by
    linarith only [hga,hbe]
  have hh := ranked_union_exponential_budget (16+4*C) (2*κ) t D (by linarith) (by linarith) ht
    (by dsimp [D]; omega) hlog
  calc
    jointLayerFailureBound s A q g β a ≤ 2*t^D*(6*e) + 4*((1+C)*t^D)*e := by
      apply add_le_add (mul_le_mul_of_nonneg_left hr (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hae (Real.exp_pos _).le (by positivity)
    _ = (16+4*C)*t^D*e := by ring
    _ ≤ Real.exp (-(2*κ*t/2)) := hh
    _ = Real.exp (-(κ*s)) := by dsimp [t]; congr 1; ring

end DenseVTSpanning.PermutationSampling
