module

public import SL_NarrowSheetWindow

@[expose] public section
namespace DenseVTSpanning

/-- One physical bound on missing indices and incident faults suffices for
the narrow-window sampler, for either type of physical sheet. -/
theorem narrow_visit_subpool_room {m k s : ℕ} {c : ℝ} (hk : 0 < k) (hkm : k ≤ m)
    (leq : s ≤ m) (cpos : 0 ≤ c) :
    let x := (k:ℝ)/m
    ((m-s:ℕ):ℝ)+c+1 ≤ x^2*m/10^12 →
    0 < s ∧ (1-(coreRectangleGain k m/32768)/4)*(m:ℝ) ≤ s ∧
      2*((m-s:ℕ)+c+1) ≤ k ∧
      (c+1)*m ≤ (coreRectangleMass k m/32768)*(m:ℝ)^2/2 := by
  intro x loss
  have mpos : (0:ℝ) < m := Nat.cast_pos.mpr (hk.trans_le hkm)
  have xpos : 0 < x := div_pos (Nat.cast_pos.mpr hk) mpos
  have xone : x ≤ 1 := (div_le_one mpos).mpr (Nat.cast_le.mpr hkm)
  have x2 : x^2 ≤ x := by nlinarith only [mul_nonneg xpos.le (sub_nonneg.mpr xone)]
  have xk : x*(m:ℝ) = k := div_mul_cancel₀ _ mpos.ne'
  have lose : ((m-s:ℕ):ℝ) = m-(s:ℝ) := Nat.cast_sub leq
  rw [lose] at loss
  have window : coreRectangleWindow k m = x/16 := by unfold coreRectangleWindow; dsimp only [x]; ring
  have gain : coreRectangleGain k m = x/2560 := by unfold coreRectangleGain; rw [window]; ring
  have mass : coreRectangleMass k m = x^2/5120 := by unfold coreRectangleMass; rw [window]; ring
  have x2m := mul_le_mul_of_nonneg_right x2 mpos.le
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hempty
    have h0 : s = 0 := by omega
    rw [h0,Nat.cast_zero] at loss
    nlinarith only [loss,cpos,mpos.le,mul_le_mul_of_nonneg_right (x2.trans xone) mpos.le]
  · rw [gain]
    nlinarith only [loss,cpos,x2m,mul_nonneg xpos.le mpos.le]
  · rw [lose]
    nlinarith only [loss,x2m,xk,mul_nonneg xpos.le mpos.le]
  · rw [mass]
    have oc : c+1 ≤ x^2*m/10^12 := by linarith only [loss,(Nat.cast_le (α:=ℝ)).mpr leq]
    nlinarith only [mul_le_mul_of_nonneg_right oc mpos.le,mul_nonneg (sq_nonneg x) (sq_nonneg (m:ℝ))]

end DenseVTSpanning
