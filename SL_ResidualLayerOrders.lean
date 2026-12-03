module

public import SL_ResidualReservationBudget
public import SL_PairedFreeOrders

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section

/-- Start with physical matching projections and labelled terminals in each
block. Simultaneously round the global orders, reserve split pairs, and fill
all signed and balanced singleton slots with actual surviving vertices.
The remaining intact pool in each block has exactly its total sample quota. -/
theorem paired_layer_orders_with_physical_reservations {T B V : Type*}
    [Fintype T] [Nonempty T] [Fintype B] [Nonempty B] [DecidableEq V]
    (I : B → Type*) [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
    (e f : ∀ b, I b ↪ V) (F D : Finset V) (layers : T → Finset V)
    (hFD : Disjoint F D) (hsub : ∀ t, layers t ⊆ D)
    (howner : ∀ v ∈ D, ∃! t, v ∈ layers t)
    (hprotect : ∀ b i, ¬ (e b i ∈ F ∪ D ∧ f b i ∈ F ∪ D))
    (m : ℕ) (hm : 0 < m) (hmB : ∀ b, Fintype.card (I b) = m)
    (ell : T → ℕ) (plus minus : T → B → ℕ) :
    let fA := fun b => ((Finset.univ.map (e b)) ∩ F).card
    let fB := fun b => ((Finset.univ.map (f b)) ∩ F).card
    let terminal := fun t b => (matchedTerminalPairs (e b) (f b) (layers t)).card
    let S := fun b => freePairPool (e b) (f b) (F ∪ D)
    let q := fun b => (∑ t, plus t b) - fB b
    (∑ t, ell t) + (∑ b, fA b) + (∑ b, fB b) = 2*(Fintype.card B*m) →
    (∀ t, ell t % 2 = ((∑ b, plus t b) + (∑ b, minus t b)) % 2) →
    (∀ t, 2*((∑ b, plus t b) + (∑ b, minus t b)) ≤ ell t) →
    (∀ b, fA b + (∑ t, plus t b) = fB b + (∑ t, minus t b)) →
    (∀ b, 2*(fA b + (∑ t, plus t b)) ≤ m) →
    (∀ t b, (terminal t b : ℝ) + ((min (fA b) (fB b) : ℕ) : ℝ)*(ell t : ℝ)/(∑ i, (ell i : ℝ)) + 2
      ≤ (ell t : ℝ)/(16*(Fintype.card B : ℝ))) →
    ∃ (s residual : T → B → ℕ) (Q : ∀ b, Finset (I b)),
      (∀ b, Q b ⊆ S b ∧ (Q b).card = q b ∧ (S b \ Q b).card = ∑ t, s t b) ∧
      (∀ b, Nonempty ((Σ t, Fin (plus t b) ⊕ Fin (residual t b)) ≃
          ↥(matchedSingletonPool (e b) (f b) F (Q b))) ∧
        Nonempty ((Σ t, Fin (minus t b) ⊕ Fin (residual t b)) ≃
          ↥(matchedSingletonPool (f b) (e b) F (Q b)))) ∧
      (∀ t, 2*((∑ b, s t b) + (∑ b, terminal t b) + (∑ b, residual t b)) +
        (∑ b, plus t b) + (∑ b, minus t b) = ell t) ∧
      ∀ t b, (ell t : ℝ)/(16*(Fintype.card B : ℝ)) ≤ (s t b : ℝ) := by
  intro fA fB terminal S q hglobal hparity hlocal hbal hblock hcharge
  obtain ⟨s,r,hr,_,_,hc,hrow,hmin⟩ := paired_free_orders ell plus minus terminal fA fB m
    hm hglobal hparity hlocal hbal hblock hcharge
  have chooseQ (b : B) := realize_router_reservations (e b) (f b) F D hFD (hprotect b) layers hsub howner
    (fun t => plus t b) (fun t => minus t b) (fun t => r t b) (fun t => s t b)
    (by simpa only [Nat.add_comm (fA b),Nat.add_comm (fB b)] using hbal b) (hr b)
    ((hc b).trans (hmB b).symm)
  choose Q hQ using chooseQ
  exact ⟨s,r,Q,fun b => ⟨(hQ b).1,(hQ b).2.1,(hQ b).2.2.1⟩,
    fun b => (hQ b).2.2.2,hrow,hmin⟩

end
end DenseVTSpanning
