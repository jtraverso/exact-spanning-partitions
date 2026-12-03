module

public import SL_RoundTransport

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators
noncomputable section

/-- Round the balanced order table and subtract all the preassigned vertices
or pairs. The resulting orders have both margins exactly, including the
charges, and each free order is at least a sixteenth of the component order
divided by the block count. -/
theorem transport_free_orders {I J : Type*} [Fintype I] [Fintype J]
    (ell a : I → ℕ) (c : J → ℕ) (charge : I → J → ℕ) (r total : ℕ)
    (hr : 0 < r) (hm : 0 < total)
    (hrows : ∑ i, a i = total) (hcols : ∑ j, c j = total)
    (hrow : ∀ i, ell i ≤ 4*a i) (hcol : ∀ j, total ≤ 2*r*c j)
    (hcharge : ∀ i j, 16*r*(charge i j+1) ≤ ell i) :
    ∃ s : I → J → ℕ,
      (∀ i, (∑ j, s i j) + (∑ j, charge i j) = a i) ∧
      (∀ j, (∑ i, s i j) + (∑ i, charge i j) = c j) ∧
      (∀ i j, (ell i : ℝ)/(16*r) ≤ (s i j : ℝ)) ∧
      ∀ i j, |((s i j+charge i j : ℕ) : ℝ)-(a i:ℝ)*(c j:ℝ)/total| < 1 := by
  obtain ⟨N,hNrow,hNcol,hN⟩ := proportional_transport_margins a c total hm hrows hcols
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hmR : (0 : ℝ) < total := Nat.cast_pos.mpr hm
  have h8 : (0 : ℝ) < 8*r := by positivity
  have h16 : (0 : ℝ) < 16*r := by positivity
  have cell (i : I) (j : J) :
      charge i j ≤ N i j ∧ (ell i:ℝ)/(16*r) ≤ ((N i j-charge i j : ℕ):ℝ) := by
    have hprod : ell i*total ≤ (a i*c j)*(8*r) := calc
      ell i*total ≤ (4*a i)*(2*r*c j) := Nat.mul_le_mul (hrow i) (hcol j)
      _ = (a i*c j)*(8*r) := by ring
    have ideal : (ell i:ℝ)/(8*r) ≤ (a i:ℝ)*(c j:ℝ)/total := by
      apply (div_le_div_iff₀ h8 hmR).mpr
      exact_mod_cast hprod
    have reserve : (charge i j:ℝ)+1 ≤ (ell i:ℝ)/(16*r) := by
      apply (le_div_iff₀ h16).mpr
      have hc : (charge i j+1)*(16*r) ≤ ell i := by
        simpa only [Nat.mul_comm (charge i j+1)] using hcharge i j
      exact_mod_cast hc
    have twice : (ell i:ℝ)/(8*r) = 2*((ell i:ℝ)/(16*r)) := by
      field_simp
      <;> ring
    have rounded := (abs_lt.mp (hN i j).2).1
    change -1 < (N i j:ℝ) - (a i:ℝ)*(c j:ℝ)/total at rounded
    have remain : (ell i:ℝ)/(16*r) ≤ (N i j:ℝ) - (charge i j:ℝ) := by
      linarith only [ideal,reserve,twice,rounded]
    have enough : charge i j ≤ N i j := by
      have h0 : (0:ℝ) ≤ (ell i:ℝ)/(16*r) := by positivity
      exact_mod_cast (show (charge i j:ℝ) ≤ (N i j:ℝ) by linarith only [h0,remain])
    exact ⟨enough,by rwa [Nat.cast_sub enough]⟩
  let s (i : I) (j : J) := N i j-charge i j
  have put (i : I) (j : J) : s i j + charge i j = N i j :=
    Nat.sub_add_cancel (cell i j).1
  refine ⟨s,?_,?_,fun i j => (cell i j).2,?_⟩
  · intro i
    simpa only [← Finset.sum_add_distrib,put] using (show ∑ j, N i j = a i from hNrow i)
  · intro j
    simpa only [← Finset.sum_add_distrib,put] using (show ∑ i, N i j = c j from hNcol j)
  · intro i j
    rw [put]
    exact (hN i j).2

end
end DenseVTSpanning
