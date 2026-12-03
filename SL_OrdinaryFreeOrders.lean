module

public import SL_FreeOrderTransport

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Ordinary blocks have equal order before faults. The survivor count, the
fault counts and the prescribed terminals determine an allocation of every
remaining vertex count with the requested free order in each cell. -/
theorem ordinary_free_orders {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (ell : I → ℕ) (fault : J → ℕ) (terminal : I → J → ℕ) (m : ℕ)
    (hm : 0 < m)
    (hglobal : (∑ i, ell i) + (∑ j, fault j) = Fintype.card J*m)
    (hf : ∀ j, 2*fault j ≤ m)
    (ht : ∀ i j, 16*Fintype.card J*(terminal i j+1) ≤ ell i) :
    ∃ s : I → J → ℕ,
      (∀ i, (∑ j, s i j) + (∑ j, terminal i j) = ell i) ∧
      (∀ j, (∑ i, s i j) + (∑ i, terminal i j) + fault j = m) ∧
      ∀ i j, (ell i:ℝ)/(16*(Fintype.card J:ℝ)) ≤ (s i j : ℝ) := by
  let c (j : J) := m-fault j
  have hcol (j : J) : c j+fault j = m ∧ m ≤ 2*c j := by
    have h := hf j
    dsimp only [c]
    omega
  have total : (∑ j, c j)+(∑ j, fault j) = Fintype.card J*m := by
    simpa [Finset.sum_add_distrib,nsmul_eq_mul] using
      (Finset.sum_congr (rfl : (Finset.univ : Finset J) = Finset.univ) (fun j _ => (hcol j).1))
  have equal : (∑ j, c j) = ∑ i, ell i := by omega
  let j₀ : J := Classical.choice inferInstance
  have hle : c j₀ ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ j₀)
  have hp : 0 < ∑ i, ell i := by have := (hcol j₀).2; omega
  have bound (j : J) : (∑ i, ell i) ≤ 2*Fintype.card J*c j := calc
    (∑ i, ell i) ≤ Fintype.card J*m := by omega
    _ ≤ Fintype.card J*(2*c j) := Nat.mul_le_mul_left _ (hcol j).2
    _ = 2*Fintype.card J*c j := by ring
  obtain ⟨s,hsrow,hscol,hslow,_⟩ := transport_free_orders ell ell c terminal (Fintype.card J)
    (∑ i, ell i) Fintype.card_pos hp rfl equal (fun i => by omega) bound ht
  exact ⟨s,hsrow,fun j => by rw [hscol]; exact (hcol j).1,hslow⟩

end
end DenseVTSpanning
