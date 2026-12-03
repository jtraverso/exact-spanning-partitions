module

public import SL_SixthLayerScale

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

private theorem sixth_pin_cost (t Q H δ r d s : ℝ)
    (ht : 1 ≤ t) (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hδ : 0 < δ) (hd : 0 < d)
    (hr : δ ≤ r*t) (hconst : d*Q ≤ H*δ) (hs : H*t^3 ≤ s) :
    Q*t ≤ s*(r/d) := by
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := pos_of_mul_pos_left (hδ.trans_le hr) ht0.le
  have hδr : δ/t ≤ r := (div_le_iff₀ ht0).mpr hr
  have hq : Q ≤ H*δ/d := (le_div_iff₀ hd).mpr (by linarith only [hconst])
  calc
    Q*t ≤ Q*t^2 := mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left ht ht0.le]) hQ
    _ ≤ (H*δ/d)*t^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg t)
    _ = (H*t^3)*((δ/t)/d) := by field_simp [ht0.ne',hd.ne'] <;> ring
    _ ≤ s*(r/d) := mul_le_mul hs (div_le_div_of_nonneg_right hδr hd.le)
      (by positivity) (le_trans (mul_nonneg hH (pow_nonneg ht0.le 3)) hs)

/-- Uniform sixth-power threshold for the whole sampling step. The constants
depend only on the given coefficients of the gain, mass, degree and anchor
count. The integer witness length is rounded up separately at each density. -/
theorem sixth_power_layer_threshold (cg cb ca C : ℝ)
    (hg0 : 0 < cg) (hb0 : 0 < cb) (ha0 : 0 < ca) (hC : 0 ≤ C) :
    ∃ c H : ℝ, 0 < c ∧ 0 < H ∧ ∀ (x g β a : ℝ) (s A : ℕ),
      0 < x → x ≤ 1 → cg*x ≤ g → cb*x^2 ≤ β → ca*x ≤ a →
      H/x^6 ≤ s → (A : ℝ) ≤ C*s →
      let q := ⌈256/β⌉₊
      let κ := c*x^2
      0 < q ∧ 16/(q : ℝ) ≤ β/16 ∧ 0 < κ ∧ κ ≤ 1 ∧
      JointLayerSize s q g β a ∧ (2/κ)*Real.log (8/κ) ≤ (s : ℝ) ∧
      jointLayerFailureBound s A q g β a ≤ Real.exp (-(κ*s)) := by
  let c := min 1 (min (cg^2/4096) (min (cb/512) (ca^2/256)))
  let Q := 256/cb+4
  let H := max 1 (max (2*(16+4*C+Q*(2/c+Q+1))/c)
    (max (16/c^2) (max (16*Q/cg) (max (256*Q/cb) (4*Q/ca)))))
  have hc : 0 < c := by dsimp [c]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcG : c ≤ cg^2/4096 := (min_le_right _ _).trans (min_le_left _ _)
  have hcB : c ≤ cb/512 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcA : c ≤ ca^2/256 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have H1 : 2*(16+4*C+Q*(2/c+Q+1))/c ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have H2 : 16/c^2 ≤ H := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have H3 : 16*Q/cg ≤ H := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have H4 : 256*Q/cb ≤ H := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have H5 : 4*Q/ca ≤ H := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  refine ⟨c,H,hc,hH,?_⟩
  intro x g β a s A hx hx1 hg hb ha hs hA
  let t := 1/x^2
  let q := ⌈256/β⌉₊
  have hx2 : 0 < x^2 := sq_pos_of_pos hx
  have hxx : x^2 ≤ x := by nlinarith only [mul_le_mul_of_nonneg_left hx1 hx.le]
  have ht : 1 ≤ t := (le_div_iff₀ hx2).mpr (by linarith only [hxx,hx1])
  have ht0 : 0 < t := by linarith
  have hpow : H*t^3 ≤ (s : ℝ) := by
    convert hs using 1
    dsimp only [t]
    field_simp [hx.ne'] <;> ring
  have hscale (z u : ℝ) (hz : 0 ≤ z) (hu : z*x ≤ u) : z ≤ u*t := by
    change z ≤ u*(1/x^2)
    rw [mul_one_div]
    exact (le_div_iff₀ hx2).mpr ((mul_le_mul_of_nonneg_left hxx hz).trans hu)
  have hbscale : cb ≤ β*t := by
    change cb ≤ β*(1/x^2)
    rw [mul_one_div]
    exact (le_div_iff₀ hx2).mpr hb
  obtain ⟨hq,hqcost,hqsize⟩ := ceil_layer_witness β cb t hb0 ht hbscale
  change ((q+3 : ℕ) : ℝ) ≤ Q*t at hqsize
  have hsc : 0 < s := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hH (pow_pos ht0 _)) hpow)
  have hconst := (div_le_iff₀ hc).mp H1
  have hlocal := (div_le_iff₀ (sq_pos_of_pos hc)).mp H2
  have hbudget := sixth_layer_log_budget s q t Q c H C ht hQ.le hc hC hqsize
    (by linarith only [hconst]) (by linarith only [hlocal]) hpow
  have he : c/t = c*x^2 := by dsimp [t]; field_simp [hx.ne']
  rw [he] at hbudget
  have hsize : JointLayerSize s q g β a := by
    refine ⟨hsc,hqsize.trans ?_,hqsize.trans ?_,?_⟩
    · exact sixth_pin_cost t Q H cg g 16 s ht hQ.le hH.le hg0 (by norm_num)
        (hscale cg g hg0.le hg) ((div_le_iff₀ hg0).mp H3) hpow
    · exact sixth_pin_cost t Q H cb β 256 s ht hQ.le hH.le hb0 (by norm_num)
        hbscale ((div_le_iff₀ hb0).mp H4) hpow
    · have h2 : (2 : ℝ) ≤ ((q+3 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ q+3 by omega)
      exact (h2.trans hqsize).trans (sixth_pin_cost t Q H ca a 4 s ht hQ.le hH.le ha0
        (by norm_num) (hscale ca a ha0.le ha) ((div_le_iff₀ ha0).mp H5) hpow)
  have rateG : 2*(c*x^2) ≤ g^2/2048 := by
    nlinarith only [mul_le_mul_of_nonneg_right hcG hx2.le,
      pow_le_pow_left₀ (mul_nonneg hg0.le hx.le) hg 2]
  have rateB : 2*(c*x^2) ≤ β/256 := by
    nlinarith only [mul_le_mul_of_nonneg_right hcB hx2.le,hb]
  have rateA : 2*(c*x^2) ≤ a^2/128 := by
    nlinarith only [mul_le_mul_of_nonneg_right hcA hx2.le,
      pow_le_pow_left₀ (mul_nonneg ha0.le hx.le) ha 2]
  exact ⟨hq,hqcost,mul_pos hc hx2,
    (mul_le_mul_of_nonneg_right hc1 hx2.le).trans (by simpa using hxx.trans hx1),
    hsize,hbudget.2,joint_layer_exponential_budget s A q g β a (c*x^2) C hsc
      (mul_pos hc hx2) hC hA rateG rateB rateA hbudget.1⟩

end DenseVTSpanning.PermutationSampling
