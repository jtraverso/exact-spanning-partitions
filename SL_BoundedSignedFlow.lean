module

public import SL_F03Statements

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section
variable {B E : Type*} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]

private theorem gauge_abs (s : ℤ) (h : s^2=1) : |s|=1 := by
  have hz : (s-1)*(s+1) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hz with h₁|h₂
  · have : s=1 := by omega
    simp [this]
  · have : s= -1 := by omega
    simp [this]

/-- Linear superposition of the unit transfers solves each neutral signed
demand. Every coefficient is bounded by its total absolute mass. -/
theorem neutral_signed_flow (A : E → B → ℤ) (σ : B → ℤ) (o : B) (U : B → E → ℤ)
    (hσ : ∀ j, σ j^2=1) (hU : ∀ b e, |U b e| ≤ 1)
    (hunit : ∀ b j, (∑ e, U b e*A e j) =
      (if j=b then σ b else 0) - (if j=o then 1 else 0))
    (w : B → ℤ) (hw : (∑ j, σ j*w j)=0) :
    ∃ f : E → ℤ, (∀ j, ∑ e, f e*A e j = w j) ∧ ∀ e, |f e| ≤ ∑ j, |w j| := by
  let f (e : E) := ∑ b, (σ b*w b)*U b e
  refine ⟨f,?_,?_⟩
  · intro j
    have hu (b : B) : (σ b*w b) * (∑ e, U b e*A e j) =
        (if b=j then w j else 0) - (if j=o then σ b*w b else 0) := by
      simp only [hunit,mul_sub,mul_ite,mul_one,mul_zero]
      congr 1
      by_cases hbj : b=j
      · subst b
        have hs : (σ j*w j)*σ j = w j := calc
          _ = w j*(σ j)^2 := by ring
          _ = _ := by rw [hσ]; ring
        simpa using hs
      · simp only [if_neg hbj,if_neg (Ne.symm hbj)]
    calc
      ∑ e, f e*A e j = ∑ e, ∑ b, ((σ b*w b)*U b e)*A e j := by
        simp only [f,Finset.sum_mul]
      _ = ∑ b, ∑ e, ((σ b*w b)*U b e)*A e j := Finset.sum_comm
      _ = ∑ b, (σ b*w b)*(∑ e, U b e*A e j) := by simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by
        simp only [hu,Finset.sum_sub_distrib]
        by_cases ho : j=o <;> simp [ho,hw]
  · intro e
    change |∑ b, (σ b*w b)*U b e| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro b _
    rw [abs_mul,abs_mul,gauge_abs _ (hσ b),one_mul]
    simpa using mul_le_mul_of_nonneg_left (hU b e) (abs_nonneg (w b))

/-- A neutral demand or an even demand with one exceptional column admits
positive natural multiplicities on every type. The exceptional correction
and the translation by the all-ones kernel vector are both included. -/
theorem bounded_positive_signed_flow (A : E → B → ℤ) (σ : B → ℤ) (o : B) (U : B → E → ℤ)
    (hσ : ∀ j, σ j^2=1) (hU : ∀ b e, |U b e| ≤ 1)
    (hunit : ∀ b j, (∑ e, U b e*A e j) =
      (if j=b then σ b else 0) - (if j=o then 1 else 0))
    (hker : ∀ j, (∑ e, A e j)=0) (hcol : ∀ e, (∑ j, |A e j|) ≤ 2)
    (v : B → ℤ) (hex : (∑ j, σ j*v j)=0 ∨
      ((∃ e, (∑ j, σ j*A e j)=2 ∨ (∑ j, σ j*A e j)= -2) ∧
       (∃ t : ℤ, (∑ j, σ j*v j)=2*t))) :
    ∃ z : E → ℕ, (∀ e, 0 < z e ∧ (z e : ℤ) ≤ 6*(∑ j, |v j|)+1) ∧
      ∀ j, ∑ e, (z e:ℤ)*A e j = v j := by
  let N := ∑ j, |v j|
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => abs_nonneg _
  have htotal : |∑ j, σ j*v j| ≤ N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul,gauge_abs _ (hσ j),one_mul]
  have rex : ∃ (w : B → ℤ) (c : E → ℤ), (∑ j, σ j*w j)=0 ∧
      (∀ j, w j + ∑ e, c e*A e j = v j) ∧ (∀ e, |c e| ≤ N) ∧ (∑ j, |w j|) ≤ 2*N := by
    rcases hex with hz|⟨⟨d,hd⟩,t,ht⟩
    · exact ⟨v,fun _ => 0,hz,by simp,by simpa using fun (_ : E) => hN,by change N ≤ 2*N; omega⟩
    · have htbound : 2*|t| ≤ N := by simpa [ht,abs_mul] using htotal
      have hchoose : ∃ k : ℤ, (∑ j, σ j*v j) = k*(∑ j, σ j*A d j) ∧ 2*|k| ≤ N := by
        rcases hd with hp|hm
        · exact ⟨t,by rw [ht,hp]; ring,htbound⟩
        · exact ⟨-t,by rw [ht,hm]; ring,by simpa using htbound⟩
      obtain ⟨k,hk,hkbound⟩ := hchoose
      let w (j : B) := v j-k*A d j
      let c (e : E) : ℤ := if e=d then k else 0
      have hneutral : (∑ j, σ j*w j) = (∑ j, σ j*v j) - k*(∑ j, σ j*A d j) := by
        simp only [w,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      refine ⟨w,c,by rw [hneutral,hk,sub_self],?_,?_,?_⟩
      · intro j
        have hc (e : E) : c e*A e j = if e=d then k*A d j else 0 := by
          by_cases he : e=d <;> simp [c,he]
        simp [hc,w]
      · intro e
        by_cases he : e=d
        · simp only [c,if_pos he]
          omega
        · simpa [c,he] using hN
      · calc
          (∑ j, |w j|) ≤ ∑ j, (|v j| + |k| * |A d j|) := by
            apply Finset.sum_le_sum
            intro j _
            simpa only [w,sub_eq_add_neg,abs_neg,abs_mul] using abs_add_le (v j) (-(k*A d j))
          _ = N + |k| * (∑ j, |A d j|) := by simp only [N,Finset.sum_add_distrib,Finset.mul_sum]
          _ ≤ _ := by linarith only [hkbound,mul_le_mul_of_nonneg_left (hcol d) (abs_nonneg k)]
  obtain ⟨w,c,hw,hmarg,hc,hwN⟩ := rex
  obtain ⟨f,hf,hfN⟩ := neutral_signed_flow A σ o U hσ hU hunit w hw
  let K := 3*N+1
  let z (e : E) := (K+f e+c e).toNat
  have hsize (e : E) : 0 < K+f e+c e ∧ K+f e+c e ≤ 6*N+1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((hfN e).trans hwN)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hc e)
    dsimp [K]
    omega
  have hcast (e : E) : (z e : ℤ) = K+f e+c e := Int.toNat_of_nonneg (hsize e).1.le
  refine ⟨z,?_,?_⟩
  · intro e
    have hp : (0:ℤ) < (z e : ℤ) := by rw [hcast]; exact (hsize e).1
    exact ⟨by exact_mod_cast hp,(hcast e).le.trans (hsize e).2⟩
  · intro j
    simp only [hcast,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hker,mul_zero,zero_add,hf]
    exact hmarg j

end
end DenseVTSpanning
