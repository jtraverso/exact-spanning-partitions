module

public import SL_PairedRequestConnectors
public import SL_AllocationScales

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- Pay the two local quota hypotheses from the actual rounded fault allowance.
The terminal budget permits both an original pair and one closing pair beyond
the connector incidences. The estimate also pays for any number of balanced
leftover pairs bounded by the total number of faulty vertices. -/
theorem paired_quota_row_budget {α ε r n E ell f cap H T : ℝ}
    (ha : 0 < α) (ha1 : α ≤ 1) (hr : 1 ≤ r) (hblocks : r*α ≤ 2)
    (hε0 : 0 ≤ ε) (hε : ε ≤ α^3/10000000)
    (hL : 10000000/α^6 ≤ ell) (hE : 0 < E) (hellE : ell ≤ E)
    (hfault : f ≤ ε*n) (hsurv : n ≤ 2*E)
    (hcap : |cap - (2*f+1)*ell/E| < 1) (hH : H ≤ 1+2*cap)
    (hT : T ≤ 8*r*(12*H+13)+4) :
    2*H ≤ ell ∧ T + f*ell/E + 2 ≤ ell/(16*r) := by
  have hell : 0 ≤ ell := (div_pos (by norm_num : (0:ℝ)<10000000) (pow_pos ha 6)).le.trans hL
  have hsurvF : f ≤ 2*ε*E := by
    linarith only [hfault,mul_le_mul_of_nonneg_left hsurv hε0]
  have share : f*ell/E ≤ 2*ε*ell := by
    apply (div_le_iff₀ hE).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hsurvF hell]
  have ellFrac : ell/E ≤ 1 := (div_le_one hE).mpr hellE
  have expand : (2*f+1)*ell/E = 2*(f*ell/E) + ell/E := by ring
  have near := (abs_lt.mp hcap).2
  rw [expand] at near
  have row : H ≤ 5 + 8*ε*ell := by linarith only [near,share,ellFrac,hH]
  have a3 : α^3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha.le ha1 3
  have a6 : α^6 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha.le ha1 6
  have eSmall : ε ≤ 1/32 := by linarith only [hε,a3]
  have large : 20 ≤ ell := by
    nlinarith only [(div_le_iff₀ (pow_pos ha 6)).mp hL,mul_le_mul_of_nonneg_right a6 hell]
  have tBound : T ≤ 600*r*(1+8*ε*ell) := by
    nlinarith only [hT,mul_le_mul_of_nonneg_left row (by linarith : 0 ≤ r),hr,
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ r) hε0) hell]
  have scales := allocation_scales_of_density (C:=600) (η:=4*ε) (ε:=ε) ha ha1
    (by norm_num) hr hblocks (by linarith only [hε0])
    (le_trans (div_le_div_of_nonneg_right (by norm_num) (pow_pos ha 6).le) hL)
    (by linarith only [hε,pow_pos ha 3]) (by linarith only [hε,pow_pos ha 3])
  refine ⟨?_,reservation_charge_from_scales (C:=600) (h:=8*ε*ell) (η:=4*ε)
    (by norm_num) hr hε0 hE hsurv hfault hell tBound (by linarith)
    scales.1 scales.2.1 scales.2.2⟩
  nlinarith only [row,large,mul_le_mul_of_nonneg_right eSmall hell]

/-- Specialize the charge test to a compatible request on the chosen host.
The edge selection lemma supplies the vector norm and the rounded row cap;
only the incidence estimate for the chosen terminal set enters. -/
theorem paired_request_row_quota_margin {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hP : Admissible α G P) (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ))
    (i : Fin t) (cap : ℕ) (u : Fin P.r → ℤ) (T : ℕ)
    (hcap : |(cap:ℝ) - (2*(F.card:ℝ)+1)*R.order i/(n-F.card : ℕ)| < 1)
    (hH : (∑ b, |u b|) ≤ 1+2*(cap:ℤ))
    (hT : (T:ℤ) ≤ 8*(P.r:ℤ)*(12*(∑ b, |u b|)+13)+4) :
    2*(∑ b, |u b|) ≤ (R.order i:ℤ) ∧
    (T:ℝ) + (F.card:ℝ)*R.order i/(∑ j, (R.order j:ℝ)) + 2 ≤ (R.order i:ℝ)/(16*P.r) := by
  let M := n-F.card
  have hsum : (∑ j, R.order j) = M := by have hg := hR.2.2.1; dsimp only [M]; omega
  have hRM : (∑ j, (R.order j:ℝ)) = (M:ℝ) := by exact_mod_cast hsum
  have hellM : R.order i ≤ M := (Finset.single_le_sum
    (fun j _ => Nat.zero_le (R.order j)) (Finset.mem_univ i)).trans_eq hsum
  have hell : 10000000/α^6 ≤ (R.order i:ℝ) := hL.trans (Nat.cast_le.mpr (hR.2.1 i))
  have hMp : 0 < (M:ℝ) := ((div_pos (by norm_num) (pow_pos ha 6)).trans_le hell).trans_le
    (Nat.cast_le.mpr hellM)
  have hF : (F.card:ℝ) ≤ ε*n := by
    obtain ⟨d,_,h⟩ := hb.2
    apply le_trans _ h
    exact_mod_cast (show F.card ≤ F.card+extra+d+_ by omega)
  have hε0 : 0 ≤ ε := by
    by_contra! he
    have hn : 0 < (n:ℝ) := hMp.trans_le (Nat.cast_le.mpr (Nat.sub_le _ _))
    linarith only [hF,mul_neg_of_neg_of_pos he hn,Nat.cast_nonneg F.card (α:=ℝ)]
  have h2 : ε ≤ 1/2 := by
    have a3 : α^3 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ha.le ha1 3
    linarith only [hε,a3]
  have hnM : n = M+F.card := by rw [← hsum]; exact hR.2.2.1.symm
  have hrM : (n:ℝ) = (M:ℝ)+F.card := by exact_mod_cast hnM
  have surv : (n:ℝ) ≤ 2*(M:ℝ) := by
    nlinarith only [hrM,hF,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n (α:=ℝ))]
  let H : ℤ := ∑ b, |u b|
  have p := paired_quota_row_budget (H:=(H:ℝ)) (T:=(T:ℝ)) ha ha1
    (by exact_mod_cast hP.1 : (1:ℝ) ≤ P.r) hP.2.1 hε0 hε hell hMp
    (Nat.cast_le.mpr hellM) hF surv hcap (by exact_mod_cast hH) (by exact_mod_cast hT)
  rw [hRM]
  exact ⟨by exact_mod_cast p.1,p.2⟩

end
end DenseVTSpanning
