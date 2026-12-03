module

public import SL_PairedOrderMargins
public import SL_ResidualQuotas

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Compute the split-pair count and allocate the balanced leftover pairs
within one of their proportional shares. The column sum of free orders
is exactly the pool of intact pairs after the faults, terminals and split
pairs have been removed. -/
theorem paired_free_orders {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (ell : I → ℕ) (plus minus terminal : I → J → ℕ) (fA fB : J → ℕ) (m : ℕ)
    (hm : 0 < m)
    (hglobal : (∑ i, ell i) + (∑ j, fA j) + (∑ j, fB j) = 2*(Fintype.card J*m))
    (hparity : ∀ i, ell i % 2 = ((∑ j, plus i j) + (∑ j, minus i j)) % 2)
    (hlocal : ∀ i, 2*((∑ j, plus i j) + (∑ j, minus i j)) ≤ ell i)
    (hbal : ∀ j, fA j + (∑ i, plus i j) = fB j + (∑ i, minus i j))
    (hblock : ∀ j, 2*(fA j + (∑ i, plus i j)) ≤ m)
    (hcharge : ∀ i j, (terminal i j:ℝ) + ((min (fA j) (fB j):ℕ):ℝ)*(ell i:ℝ)/(∑ t, (ell t:ℝ)) + 2
                         ≤ (ell i:ℝ)/(16*(Fintype.card J:ℝ))) :
    let q := fun j => (∑ i, plus i j) - fB j
    let rem := fun j => fB j + q j - ∑ i, plus i j
    ∃ (s residual : I → J → ℕ),
      (∀ j, (∑ i, residual i j) = rem j) ∧
      (∀ i j, |(residual i j:ℝ) - (rem j:ℝ)*(ell i:ℝ)/(∑ t, (ell t:ℝ))| < 1) ∧
      (∀ j, q j = (∑ i, minus i j)-fA j ∧ rem j = fA j+q j-(∑ i, minus i j)) ∧
      (∀ j, (∑ i, s i j) + fA j + fB j + (∑ i, terminal i j) + q j = m) ∧
      (∀ i, 2*((∑ j, s i j) + (∑ j, terminal i j) + (∑ j, residual i j)) +
        (∑ j, plus i j) + (∑ j, minus i j) = ell i) ∧
      ∀ i j, (ell i:ℝ)/(16*(Fintype.card J:ℝ)) ≤ (s i j:ℝ) := by
  intro q rem
  obtain ⟨a,c,row,col,totals,hM,ha,hc⟩ :=
    paired_order_margins ell plus minus fA fB m hm hglobal hparity hlocal hbal hblock
  let E := ∑ i, (ell i:ℝ)
  have a_le_ell (i : I) : a i ≤ ell i := by have := row i; omega
  have hE : 0 < E := by
    have h : (∑ i, a i) ≤ ∑ i, ell i :=
      Finset.sum_le_sum (fun i _ => a_le_ell i)
    dsimp only [E]
    exact_mod_cast hM.trans_le h
  have split (j : J) := paired_residual_quotas (fA j) (fB j) (∑ i, plus i j) (∑ i, minus i j)
    (by simpa only [Nat.add_comm (fA j),Nat.add_comm (fB j)] using hbal j)
  have rsum (j : J) : ∑ i, (rem j:ℝ)*(ell i:ℝ)/E = rem j := by
    rw [← Finset.sum_div,← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ hE.ne'
  have allot (j : J) := round_residual_quotas (fun i => (rem j:ℝ)*(ell i:ℝ)/E) (rem j)
    (fun i => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hE.le) (rsum j)
  choose R hRsum hRerr using allot
  let charge (i : I) (j : J) := terminal i j + R j i
  have hr : 0 < Fintype.card J := Fintype.card_pos
  have h16 : (0:ℝ) < 16*Fintype.card J := by positivity
  have pay (i : I) (j : J) : 16*Fintype.card J*(charge i j+1) ≤ ell i := by
    have hmin : rem j ≤ min (fA j) (fB j) := (split j).2.2.2.2
    have frac := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin : (rem j : ℝ) ≤ (min (fA j) (fB j) : ℕ))
        (Nat.cast_nonneg (ell i) : (0:ℝ) ≤ ell i)) hE.le
    have hupper := (abs_lt.mp (hRerr j i)).2
    have hcap := hcharge i j
    change (terminal i j:ℝ) + ((min (fA j) (fB j):ℕ):ℝ)*(ell i:ℝ)/E + 2 ≤ _ at hcap
    have hp : (terminal i j:ℝ)+(R j i:ℝ)+1 ≤ (ell i:ℝ)/(16*Fintype.card J) := by
      linarith only [frac,hupper,hcap]
    have hnat : (terminal i j+R j i+1)*(16*Fintype.card J) ≤ ell i := by
      exact_mod_cast (le_div_iff₀ h16).mp hp
    simpa only [charge,Nat.mul_comm (16*Fintype.card J)] using hnat
  obtain ⟨s,hsrow,hscol,hslow,_⟩ := transport_free_orders ell a c charge (Fintype.card J)
    (∑ i, a i) hr hM rfl totals.symm ha hc pay
  refine ⟨s,fun i j => R j i,hRsum,fun i j => hRerr j i,?_,?_,?_,hslow⟩
  · intro j
    exact ⟨(split j).1,(split j).2.2.2.1⟩
  · intro j
    have hf := hscol j
    simp only [charge,Finset.sum_add_distrib,hRsum] at hf
    have hj := (col j).1
    have hle : (∑ i, plus i j) ≤ fB j+q j := (split j).2.1
    have hrem : rem j + (∑ i, plus i j) = fB j+q j := Nat.sub_add_cancel hle
    omega
  · intro i
    have hf := hsrow i
    simp only [charge,Finset.sum_add_distrib] at hf
    have hj := row i
    change 2*((∑ j, s i j)+(∑ j, terminal i j)+(∑ j, R j i)) +
      (∑ j, plus i j) + (∑ j, minus i j) = ell i
    omega

end
end DenseVTSpanning
