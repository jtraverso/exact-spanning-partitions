module

public import Mathlib

@[expose] public section
namespace DenseVTSpanning

noncomputable section

/-- Short paths for every pair but the last, including protected terminals,
consume the initial deletion budget. Their union plus the final virtual
contraction consumes only a quarter of the gain budget. -/
theorem linkage_short_path_budget (m I : ℕ) (g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1)
    (horder : 128 ≤ g*(m:ℝ)) (hcount : (I:ℝ) ≤ g^2*m/128) :
    let h := 4*⌈1/g⌉₊
    ((2+2*I+I*(h+2) : ℕ):ℝ) ≤ g*m/2 ∧ ((I*(h+2)+1 : ℕ):ℝ) ≤ g*m/4 := by
  let h : ℕ := 4*⌈1/g⌉₊
  have hc : ((⌈1/g⌉₊ : ℕ) : ℝ) < 1/g + 1 :=
    Nat.ceil_lt_add_one (show 0 ≤ 1/g by positivity)
  have hk : g*((⌈1/g⌉₊ : ℕ) : ℝ) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hc.le hg.le
    have he : g*(1/g+1) = 1+g := by field_simp [hg.ne'] <;> ring
    linarith only [h,he,hg1]
  have hh : g*((h:ℝ)+2) ≤ 10 := by
    dsimp [h]
    push_cast
    nlinarith only [hk,hg1]
  have hI0 : (0:ℝ) ≤ I := Nat.cast_nonneg _
  have hsum : g*((I:ℝ)*((h:ℝ)+2)) ≤ 10*I := by
    nlinarith only [mul_le_mul_of_nonneg_left hh hI0]
  have hIg : g*(I:ℝ) ≤ I := by simpa using mul_le_mul_of_nonneg_right hg1 hI0
  have hgm : 128*g ≤ g^2*m := by
    nlinarith only [mul_le_mul_of_nonneg_left horder hg.le]
  change ((2+2*I+I*(h+2):ℕ):ℝ) ≤ g*m/2 ∧ ((I*(h+2)+1:ℕ):ℝ) ≤ g*m/4
  push_cast
  constructor
  · by_contra! bad
    have L := mul_lt_mul_of_pos_left bad hg
    nlinarith only [hgm,hIg,hsum,hcount,hI0,L]
  · by_contra! bad
    have L := mul_lt_mul_of_pos_left bad hg
    nlinarith only [hgm,hsum,hcount,hI0,L]

/-- The Hamilton threshold paid by a single endpoint contraction on any
remaining set of at least half the ambient order. The ratio and logarithmic
terms increase by at most four each. -/
theorem linkage_hamilton_threshold (m n : ℕ) (g β γ a : ℝ)
    (hg : 0 < g) (hg1 : g ≤ 1) (hb : 0 < β) (hb1 : β ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (ha : 0 ≤ a)
    (hhalf : (m:ℝ)/2 ≤ n)
    (hscale : 256*1000000000*(a/β + Real.log (2/(γ*β*g))) ≤ γ^2*g^3*m) :
    1000000000*(min (2*a) 1/(β/2) + Real.log (2/((γ/2)*(β/2)*(g/2)))) ≤
      (γ/2)^2*(g/2)^3*n := by
  let X := 2/(γ*β*g)
  have hd : 0 < γ*β*g := by positivity
  have hd1 : γ*β*g ≤ 1 := by
    have h₁ := mul_le_mul hγ1 hb1 hb.le (by norm_num : (0:ℝ) ≤ 1)
    have h₂ := mul_le_mul (show γ*β ≤ 1 by simpa using h₁) hg1 hg.le (by norm_num : (0:ℝ) ≤ 1)
    simpa using h₂
  have hX : (2:ℝ) ≤ X := (le_div_iff₀ hd).mpr (by linarith only [hd1])
  have hxpos : 0 < X := by linarith
  have hlog : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlog' : Real.log (2/((γ/2)*(β/2)*(g/2))) ≤ 4*Real.log X := by
    have he : 2/((γ/2)*(β/2)*(g/2)) = (2:ℝ)^3*X := by
      dsimp [X]
      field_simp [hg.ne',hb.ne',hγ.ne'] <;> ring
    rw [he,Real.log_mul (by norm_num) hxpos.ne',Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hlog]
  have hratio : min (2*a) 1/(β/2) ≤ 4*(a/β) := by
    calc
      _ ≤ (2*a)/(β/2) := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := by field_simp [hb.ne'] <;> ring
  have hnon : 0 ≤ γ^2*g^3 := by positivity
  have horder := mul_le_mul_of_nonneg_left hhalf hnon
  change 256*1000000000*(a/β+Real.log X) ≤ γ^2*g^3*m at hscale
  nlinarith only [horder,hscale,hlog',hratio]

end
end DenseVTSpanning
