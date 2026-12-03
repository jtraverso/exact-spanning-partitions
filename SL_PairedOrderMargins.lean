module

public import SL_FreeOrderTransport

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Build the row and column margins of the paired allocation from the two
singleton tables, their parity, and the survivor count. The internal balance
of each block gives one common column margin on its two sides. -/
theorem paired_order_margins {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (ell : I → ℕ) (plus minus : I → J → ℕ) (fA fB : J → ℕ) (m : ℕ)
    (hm : 0 < m)
    (hglobal : (∑ i, ell i) + (∑ j, fA j) + (∑ j, fB j) = 2*(Fintype.card J*m))
    (hparity : ∀ i, ell i % 2 = ((∑ j, plus i j) + (∑ j, minus i j)) % 2)
    (hlocal : ∀ i, 2*((∑ j, plus i j) + (∑ j, minus i j)) ≤ ell i)
    (hbal : ∀ j, fA j + (∑ i, plus i j) = fB j + (∑ i, minus i j))
    (hblock : ∀ j, 2*(fA j + (∑ i, plus i j)) ≤ m) :
    ∃ (a : I → ℕ) (c : J → ℕ),
      (∀ i, 2*a i + (∑ j, plus i j) + (∑ j, minus i j) = ell i) ∧
      (∀ j, c j + fA j + (∑ i, plus i j) = m ∧ c j + fB j + (∑ i, minus i j) = m) ∧
      (∑ i, a i) = ∑ j, c j ∧ 0 < (∑ i, a i) ∧
      (∀ i, ell i ≤ 4*a i) ∧ (∀ j, (∑ i, a i) ≤ 2*Fintype.card J*c j) := by
  let a (i : I) := (ell i-((∑ j, plus i j)+(∑ j, minus i j)))/2
  let c (j : J) := m-(fA j + ∑ i, plus i j)
  have row (i : I) : 2*a i+(∑ j, plus i j)+(∑ j, minus i j) = ell i := by
    dsimp only [a]
    have he := hparity i
    have hb := hlocal i
    omega
  have col (j : J) : c j+fA j+(∑ i, plus i j) = m ∧ c j+fB j+(∑ i, minus i j) = m := by
    dsimp only [c]
    have he := hbal j
    have hb := hblock j
    omega
  have totalRow : 2*(∑ i, a i)+(∑ i, ∑ j, plus i j)+(∑ i, ∑ j, minus i j) = ∑ i, ell i := by
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum] using
      (Finset.sum_congr (rfl : (Finset.univ : Finset I) = Finset.univ) (fun i _ => row i))
  have totalA : (∑ j, c j)+(∑ j, fA j)+(∑ j, ∑ i, plus i j) = Fintype.card J*m := by
    simpa [Finset.sum_add_distrib,nsmul_eq_mul] using
      (Finset.sum_congr (rfl : (Finset.univ : Finset J) = Finset.univ) (fun j _ => (col j).1))
  have totalB : (∑ j, c j)+(∑ j, fB j)+(∑ j, ∑ i, minus i j) = Fintype.card J*m := by
    simpa [Finset.sum_add_distrib,nsmul_eq_mul] using
      (Finset.sum_congr (rfl : (Finset.univ : Finset J) = Finset.univ) (fun j _ => (col j).2))
  have commA : (∑ j, ∑ i, plus i j) = ∑ i, ∑ j, plus i j := Finset.sum_comm
  have commB : (∑ j, ∑ i, minus i j) = ∑ i, ∑ j, minus i j := Finset.sum_comm
  rw [commA] at totalA
  rw [commB] at totalB
  have totals : (∑ i, a i) = ∑ j, c j := by omega
  have low (j : J) : m ≤ 2*c j := by
    have hb := hblock j
    have he := (col j).1
    omega
  let j₀ : J := Classical.choice inferInstance
  have hsum : c j₀ ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ j₀)
  have hpositive : 0 < ∑ i, a i := by have := low j₀; omega
  refine ⟨a,c,row,col,totals,hpositive,?_,?_⟩
  · intro i
    have he := row i
    have hb := hlocal i
    omega
  · intro j
    calc
      (∑ i, a i) ≤ Fintype.card J*m := by omega
      _ ≤ Fintype.card J*(2*c j) := Nat.mul_le_mul_left _ (low j)
      _ = 2*Fintype.card J*c j := by ring

end
end DenseVTSpanning
