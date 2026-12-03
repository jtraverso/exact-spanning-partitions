module

public import Mathlib

@[expose] public section
namespace DenseVTSpanning

noncomputable section

def hamiltonLadderIndex (g : ℝ) : ℕ := ⌈1/g⌉₊
def hamiltonLadderCoverage (a β : ℝ) : ℕ := ⌈128*a/β⌉₊
def hamiltonLadderCount (m : ℕ) (q : ℕ) (γ : ℝ) : ℕ :=
  ⌈64*((q:ℝ)+3*Real.log ((m:ℝ)+1))/γ^2⌉₊

structure HamiltonScaleBounds (m : ℕ) (g β τ γ a : ℝ) (k h q P : ℕ) : Prop where
  kpos : 0 < k
  Ppos : 0 < P
  routeLength : 2 < (h:ℝ)*g
  routeRoom : (h:ℝ)+2 < β*m/2
  residualScale : 128 ≤ g*(β*(m:ℝ))
  degreeRoom : (2*τ+β/8+g/4)*(m:ℝ)+1 ≤ γ*m
  coverage : a*m ≤ (β*m/128)*q
  endpointRoom : 4*(P:ℝ) ≤ γ*m
  endpointBudget : 2*Real.log (m:ℝ)+(q:ℝ)*Real.log 2 < (P:ℝ)*γ^2/8
  allCosts : ((2*P + P*(4*k+2) + P*k*(h+2) + P*(k+1)*(h+2) : ℕ) : ℝ) ≤ g*m/4

set_option maxHeartbeats 1500000 in
/-- Explicit integer rounding of all ladder scales. The only size input at
this stage contains the actual logarithm of the physical order. -/
theorem hamilton_scale_explicit (m : ℕ) (g β τ γ a : ℝ)
    (hm : 0 < m) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (htg : 16*τ ≤ γ) (hga : γ ≤ a) (ha : a ≤ 1)
    (hlarge : 1000000*((hamiltonLadderCoverage a β : ℝ)+Real.log ((m:ℝ)+1)) ≤
      γ^2*g^3*m) :
    HamiltonScaleBounds m g β τ γ a (hamiltonLadderIndex g) (4*hamiltonLadderIndex g)
      (hamiltonLadderCoverage a β) (hamiltonLadderCount m (hamiltonLadderCoverage a β) γ) := by
  let k := hamiltonLadderIndex g
  let q := hamiltonLadderCoverage a β
  let P := hamiltonLadderCount m q γ
  let z := Real.log ((m:ℝ)+1)
  let T := (q:ℝ)+z
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hg : 0 < g := hb.trans_le hbg
  have ht : 0 < τ := hg.trans_le hgt
  have hγ : 0 < γ := by linarith
  have hγ1 : γ ≤ 1 := hga.trans ha
  have hgγ : g ≤ γ := by linarith
  have hg1 : g ≤ 1 := hgγ.trans hγ1
  have hb1 : β ≤ 1 := hbg.trans hg1
  have hγsq : γ^2 ≤ γ := by nlinarith only [mul_nonneg hγ.le (sub_nonneg.mpr hγ1)]
  have hgs : g^2 ≤ 1 := by simpa using pow_le_pow_left₀ hg.le hg1 2
  have hz : 0 ≤ z := Real.log_nonneg (by linarith only [hmR])
  have hqb : 128*a ≤ (q:ℝ)*β := (div_le_iff₀ hb).mp (Nat.le_ceil (128*a/β))
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hq1 : (1:ℝ) ≤ q := by
    by_contra! hn
    have h := mul_lt_mul_of_pos_right hn hb
    nlinarith only [h,hqb,hb,hbg,hgγ,hga]
  have hT : 1 ≤ T := by dsimp [T]; linarith
  have hlarge' : 1000000*T ≤ γ^2*g^3*m := hlarge
  have hscale : 128 ≤ g*(β*(m:ℝ)) := by
    by_contra! hbad
    have hγg : γ^2*g^2 ≤ γ :=
      (mul_le_mul_of_nonneg_left hgs (sq_nonneg γ)).trans (by simpa using hγsq)
    have hlow : 1000000*(q:ℝ) ≤ γ^2*g^3*m := by
      dsimp [T] at hlarge'
      linarith only [hlarge',hz]
    have he₁ := mul_le_mul_of_nonneg_right hlow hb.le
    have he₂ := mul_le_mul_of_nonneg_right hγg (show 0 ≤ g*(β*(m:ℝ)) by positivity)
    have he₃ := mul_lt_mul_of_pos_left hbad hγ
    nlinarith only [he₁,he₂,he₃,hqb,hga,hγ]
  have hklo : 1 ≤ g*(k:ℝ) := by
    have H := (div_le_iff₀ hg).mp (Nat.le_ceil (1/g))
    change 1 ≤ g*(⌈1/g⌉₊:ℝ)
    rw [mul_comm]
    exact H
  have hkup : g*(k:ℝ) ≤ 2 := by
    have H := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (show 0 ≤ 1/g by positivity)) hg
    have he : g*(1/g) = 1 := by field_simp [hg.ne']
    rw [mul_add,he,mul_one] at H
    change g*(⌈1/g⌉₊:ℝ) ≤ 2
    linarith
  have hkn : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hkpos : 0 < k := by
    by_contra! h
    have he : k=0 := by omega
    rw [he,Nat.cast_zero,mul_zero] at hklo
    linarith only [hklo]
  have hPlo : 64*((q:ℝ)+3*z) ≤ (P:ℝ)*γ^2 :=
    (div_le_iff₀ (sq_pos_of_pos hγ)).mp (Nat.le_ceil _)
  have hPup : (P:ℝ)*γ^2 ≤ 193*T := by
    have hd : 0 ≤ 64*((q:ℝ)+3*z)/γ^2 := by positivity
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hd) (sq_pos_of_pos hγ)
    change (P:ℝ)*γ^2 < (64*((q:ℝ)+3*z)/γ^2+1)*γ^2 at hh
    rw [add_mul,div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hγ)),one_mul] at hh
    dsimp [T] at *
    linarith only [hh,hγsq,hγ1,hq1,hz]
  have hPpos : 0 < P := by
    by_contra! h
    have he : P=0 := by omega
    rw [he,Nat.cast_zero,zero_mul] at hPlo
    linarith
  have hPn : (0:ℝ) ≤ P := Nat.cast_nonneg _
  let N : ℕ := 2*P+P*(4*k+2)+P*k*(4*k+2)+P*(k+1)*(4*k+2)
  have hN : (N:ℝ)*g^2 ≤ 104*(P:ℝ) := by
    have hgk : 0 ≤ g*(k:ℝ) := mul_nonneg hg.le hkn
    have hplus : 0 ≤ 2+g*(k:ℝ) := by linarith only [hgk]
    have ht₂ : (g*(k:ℝ))^2 ≤ 4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hkup) hplus]
    have h₁ := mul_le_mul_of_nonneg_right hkup hg.le
    have hpoly : (8*(k:ℝ)^2 + 12*k + 6)*g^2 ≤ 104 := by
      nlinarith only [ht₂,h₁,hg1,hgs]
    dsimp [N]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hpoly hPn]
  have hcost : (N:ℝ) ≤ g*m/4 := by
    by_contra! hc
    have h₁ := mul_le_mul_of_nonneg_right hN (sq_nonneg γ)
    have h₂ := mul_lt_mul_of_pos_right hc (show 0 < g^2*γ^2 by positivity)
    nlinarith only [h₁,h₂,hPup,hlarge',hT]
  have hroom : 4*(P:ℝ) ≤ γ*m := by
    have hpN : 2*P ≤ N := by dsimp [N]; omega
    have hpNR : 2*(P:ℝ) ≤ (N:ℝ) := by exact_mod_cast hpN
    linarith only [hpNR,hcost,mul_le_mul_of_nonneg_right hgγ hmR.le,
      mul_nonneg hg.le hmR.le]
  have hγm : 128 ≤ γ*m := by
    have hh := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hg.le hmR.le)
    nlinarith only [hh,hscale,mul_le_mul_of_nonneg_right hgγ hmR.le]
  have hdeg : (2*τ+β/8+g/4)*(m:ℝ)+1 ≤ γ*m := by
    have hcoef : 2*τ+β/8+g/4 ≤ γ/2 := by linarith only [hgt,hbg,htg,ht]
    nlinarith only [mul_le_mul_of_nonneg_right hcoef hmR.le,hγm]
  have hroom' : ((4*k:ℕ):ℝ)+2 < β*m/2 := by
    push_cast
    by_contra! hc
    nlinarith only [mul_le_mul_of_nonneg_left hc hg.le,hkup,hg1,hscale]
  have hpbudget : 2*Real.log (m:ℝ)+(q:ℝ)*Real.log 2 < (P:ℝ)*γ^2/8 := by
    have hlog : Real.log (m:ℝ) ≤ z := Real.log_le_log hmR (by linarith)
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith only [hh]
    linarith only [hPlo,hlog,hq1,hz,mul_le_mul_of_nonneg_left hlog2 hq0]
  refine ⟨hkpos,hPpos,?_,hroom',hscale,hdeg,?_,hroom,hpbudget,hcost⟩
  · change ((4*k:ℕ):ℝ)*g > 2
    push_cast
    nlinarith only [hklo]
  · nlinarith only [mul_le_mul_of_nonneg_right hqb hmR.le]

/-- Remove the ambient-order logarithm from the ladder budget. The absolute
constant is explicit; the remaining logarithm involves only the parameters. -/
theorem hamilton_scale_log_absorption (m : ℕ) (g β γ a : ℝ)
    (hb : 0 < β) (hbg : β ≤ g) (hgγ : g ≤ γ) (hγa : γ ≤ a) (ha : a ≤ 1)
    (hm : 1000000000*(a/β + Real.log (2/(γ*β*g))) ≤ γ^2*g^3*m) :
    1000000*((hamiltonLadderCoverage a β : ℝ)+Real.log ((m:ℝ)+1)) ≤ γ^2*g^3*m := by
  let A := γ^2*g^3
  let D := γ*β*g
  let X := 2/D
  let r := a/β
  have hg := hb.trans_le hbg
  have hγ := hg.trans_le hgγ
  have ha0 := hγ.trans_le hγa
  have hγ1 := hγa.trans ha
  have hg1 := hgγ.trans hγ1
  have hb1 := hbg.trans hg1
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hA1 : A ≤ 1 := by
    have h₁ : γ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hγ.le hγ1 2
    have h₂ : g^3 ≤ 1 := by simpa using pow_le_pow_left₀ hg.le hg1 3
    dsimp [A]
    simpa using mul_le_mul h₁ h₂ (pow_nonneg hg.le 3) (by norm_num : (0:ℝ) ≤ 1)
  have hγβ : γ*β ≤ γ := by simpa using mul_le_mul_of_nonneg_left hb1 hγ.le
  have hDγ : D ≤ γ := by
    have h₁ := mul_le_mul_of_nonneg_right hγβ hg.le
    have h₂ := mul_le_mul_of_nonneg_left hg1 hγ.le
    dsimp [D]
    linarith
  have hDg : D ≤ g := by
    simpa only [D,one_mul] using mul_le_mul_of_nonneg_right (hγβ.trans hγ1) hg.le
  have hX1 : 1 ≤ X := (le_div_iff₀ hD).mpr (by simpa using (hDg.trans hg1).trans (by norm_num : (1:ℝ) ≤ 2))
  have hx := Real.log_nonneg hX1
  have hlogu (u : ℝ) (hu : 0 < u) (hDu : D ≤ u) : -Real.log u ≤ Real.log X := by
    rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr hu)
    rw [← one_div]
    apply (div_le_div_iff₀ hu hD).mpr
    linarith
  have logA : Real.log A = 2*Real.log γ + 3*Real.log g := by
    rw [show A = γ^2*g^3 from rfl,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    all_goals norm_num
  have h22 : Real.log (4000000:ℝ) ≤ 22 := by
    calc
      _ ≤ Real.log ((2:ℝ)^22) := Real.log_le_log (by norm_num) (by norm_num)
      _ = 22 * Real.log 2 := by rw [Real.log_pow] <;> norm_num
      _ ≤ _ := by
        have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        linarith
  let z := ((m:ℝ)+1)*A/4000000
  have hz : 0 < z := by dsimp [z]; positivity
  have hlogsplit : Real.log ((m:ℝ)+1) = Real.log z + Real.log (4000000:ℝ) - Real.log A := by
    dsimp [z]
    rw [Real.log_div (by positivity) (by norm_num),Real.log_mul (by positivity) hA.ne']
    ring
  have hM : Real.log ((m:ℝ)+1) ≤ A*(m:ℝ)/4000000 + 23 + 5*Real.log X := by
    have h := Real.log_le_sub_one_of_pos hz
    dsimp [z] at h
    rw [hlogsplit,logA]
    nlinarith only [h,h22,hlogu γ hγ hDγ,hlogu g hg hDg,hA1]
  have hr : 1 ≤ r := (le_div_iff₀ hb).mpr (by
    simpa using ((hbg.trans hgγ).trans hγa))
  have hq : (hamiltonLadderCoverage a β : ℝ) ≤ 128*r+1 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 128*a/β by positivity)
    change (⌈128*a/β⌉₊ : ℝ) ≤ 128*(a/β)+1
    rw [← mul_div_assoc]
    exact h.le
  change 1000000000*(r+Real.log X) ≤ A*(m:ℝ) at hm
  change _ ≤ A*(m:ℝ)
  linarith only [hM,hq,hm,hr,hx]

/-- All integer scales are available at the order
C * γ⁻² * g⁻³ * (a/β + log(2/(γβg))), with C = 10⁹. -/
theorem hamilton_scale_at_threshold (m : ℕ) (g β τ γ a : ℝ)
    (hm : 0 < m) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (htg : 16*τ ≤ γ) (hga : γ ≤ a) (ha : a ≤ 1)
    (hlarge : 1000000000*(a/β + Real.log (2/(γ*β*g))) ≤ γ^2*g^3*m) :
    HamiltonScaleBounds m g β τ γ a (hamiltonLadderIndex g) (4*hamiltonLadderIndex g)
      (hamiltonLadderCoverage a β) (hamiltonLadderCount m (hamiltonLadderCoverage a β) γ) := by
  apply hamilton_scale_explicit m g β τ γ a hm hb hbg hgt htg hga ha
  apply hamilton_scale_log_absorption m g β γ a hb hbg _ hga ha hlarge
  linarith only [hb,hbg,hgt,htg]

end
end DenseVTSpanning
