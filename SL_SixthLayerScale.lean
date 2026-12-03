module

public import SL_JointLayerBudget

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

/-- At inverse squared density t, the witness length grows linearly in t.
The ceiling chooses an integer meeting both the error bound and that scale. -/
theorem ceil_layer_witness (β b t : ℝ) (hb : 0 < b) (ht : 1 ≤ t)
    (hβ : b ≤ β*t) :
    let q := ⌈256/β⌉₊
    0 < q ∧ 16/(q : ℝ) ≤ β/16 ∧ ((q+3 : ℕ) : ℝ) ≤ (256/b+4)*t := by
  have ht0 : 0 < t := by linarith
  have hb' : 0 < β := pos_of_mul_pos_left (hb.trans_le hβ) ht0.le
  let q := ⌈256/β⌉₊
  have hq : 0 < q := Nat.one_le_ceil_iff.mpr (by positivity)
  have hqlo : 256/β ≤ (q : ℝ) := Nat.le_ceil _
  have hqhi : (q : ℝ) < 256/β+1 := Nat.ceil_lt_add_one (by positivity)
  have hc : 256 ≤ q*β := (div_le_iff₀ hb').mp hqlo
  have hratio : 256/β ≤ (256/b)*t := by
    apply (div_le_iff₀ hb').mpr
    calc
      256 = (256/b)*b := by field_simp [hb.ne']
      _ ≤ (256/b)*(β*t) := mul_le_mul_of_nonneg_left hβ (by positivity)
      _ = _ := by ring
  refine ⟨hq,(div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr (by nlinarith only [hc]),?_⟩
  change ((q+3 : ℕ) : ℝ) ≤ _
  push_cast
  linarith only [hqhi,hratio,ht]

private theorem scaled_rank_log (t Q c d : ℝ) (ht : 1 ≤ t)
    (hc : 0 < c) (hd : 0 < d) (hsize : d ≤ Q*t) :
    Real.log (4*d/(2*(c/t))) ≤ (2/c+Q+1)*t := by
  have ht0 : 0 < t := by linarith
  have hc' : 0 < 2/c := by positivity
  have he : 4*d/(2*(c/t)) = (2/c*d)*t := by field_simp [hc.ne',ht0.ne'] <;> ring
  rw [he,Real.log_mul (mul_pos hc' hd).ne' ht0.ne',Real.log_mul hc'.ne' hd.ne']
  have h1 := Real.log_le_sub_one_of_pos hc'
  have h2 := Real.log_le_sub_one_of_pos hd
  have h3 := Real.log_le_sub_one_of_pos ht0
  have h4 := le_mul_of_one_le_right hc'.le ht
  linarith only [h1,h2,h3,h4,hsize]

/-- One cubic threshold in t (sixth power in inverse density) pays the
ranked logarithmic prefactor and the asymmetric local lemma condition.
All capital parameters here are constant in the pool size and density. -/
theorem sixth_layer_log_budget (s q : ℕ) (t Q c H C : ℝ)
    (ht : 1 ≤ t) (hQ : 0 ≤ Q) (hc : 0 < c) (hC : 0 ≤ C)
    (hdegree : ((q+3 : ℕ) : ℝ) ≤ Q*t)
    (hconst : 2*(16+4*C + Q*(2/c+Q+1)) ≤ c*H)
    (hlocal : 16 ≤ c^2*H) (hs : H*t^3 ≤ s) :
    Real.log (16+4*C) + ((q+2 : ℕ) : ℝ)*Real.log (4*((q+2 : ℕ) : ℝ)/(2*(c/t))) ≤
      2*(c/t)*s/4 ∧
      (2/(c/t))*Real.log (8/(c/t)) ≤ (s : ℝ) := by
  let d : ℝ := (q+2 : ℕ)
  let B := 2/c+Q+1
  let F := 16+4*C
  have ht0 : 0 < t := by linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hdQ : d ≤ Q*t := by
    dsimp [d]
    push_cast at hdegree ⊢
    linarith
  have hlog := scaled_rank_log t Q c d ht hc hd hdQ
  have hprod : d*Real.log (4*d/(2*(c/t))) ≤ Q*t*(B*t) :=
    (mul_le_mul_of_nonneg_left hlog hd.le).trans
      (mul_le_mul_of_nonneg_right hdQ (mul_nonneg hB ht0.le))
  have hsq : 1 ≤ t^2 := one_le_pow₀ ht
  have hFlog : Real.log F ≤ F*t^2 :=
    (by linarith only [Real.log_le_sub_one_of_pos hF] : Real.log F ≤ F).trans
      (le_mul_of_one_le_right hF.le hsq)
  have hcH : 2*(F+Q*B) ≤ c*H := hconst
  constructor
  · change Real.log F+d*Real.log (4*d/(2*(c/t))) ≤ _
    calc
      _ ≤ F*t^2+Q*t*(B*t) := add_le_add hFlog hprod
      _ = (F+Q*B)*t^2 := by ring
      _ ≤ (c*(s : ℝ))/(2*t) := by
        apply (le_div_iff₀ (mul_pos (by norm_num) ht0)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hcH (pow_nonneg ht0.le 3),
          mul_le_mul_of_nonneg_left hs hc.le]
      _ = _ := by ring
  · have hct : 0 < c/t := div_pos hc ht0
    have hlog' : Real.log (8/(c/t)) ≤ 8/(c/t) :=
      by linarith only [Real.log_le_sub_one_of_pos (show 0 < 8/(c/t) by positivity)]
    calc
      _ ≤ (2/(c/t))*(8/(c/t)) := mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = (16/c^2)*t^2 := by field_simp [hc.ne',ht0.ne'] <;> ring
      _ ≤ H*t^3 := by
        have hH : 16/c^2 ≤ H := (div_le_iff₀ (sq_pos_of_pos hc)).mpr (by linarith only [hlocal])
        have hHt : 0 ≤ H := le_trans (by positivity) hH
        have hsq3 : t^2 ≤ t^3 := by
          calc
            _ ≤ t^2*t := le_mul_of_one_le_right (sq_nonneg _) ht
            _ = _ := by ring
        exact (mul_le_mul_of_nonneg_right hH (sq_nonneg t)).trans
          (mul_le_mul_of_nonneg_left hsq3 hHt)
      _ ≤ _ := hs

end DenseVTSpanning.PermutationSampling
