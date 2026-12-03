module

public import SL_ResidualTerminalPairs

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section
variable {I V T : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
variable [Fintype T] [Nonempty T]

/-- Reconcile the exact protected-pool loss with the physical per-layer
terminal counts. This applies to any embedding of the two matching sheets. -/
theorem protected_pool_terminal_accounting (e f : I ↪ V) (F D : Finset V)
    (hFD : Disjoint F D) (hprotect : ∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D))
    (layer : T → Finset V) (hsub : ∀ t, layer t ⊆ D)
    (howner : ∀ v ∈ D, ∃! t, v ∈ layer t) :
    (freePairPool e f (F ∪ D)).card + ((Finset.univ.map e) ∩ F).card +
      ((Finset.univ.map f) ∩ F).card + (∑ t, (matchedTerminalPairs e f (layer t)).card) =
      Fintype.card I := by
  let own (v : V) : T := if h : v ∈ D then Classical.choose (howner v h) else Classical.choice inferInstance
  have own_iff {v : V} (h : v ∈ D) (t : T) : own v = t ↔ v ∈ layer t := by
    have hs := Classical.choose_spec (howner v h)
    simp only [own,dif_pos h]
    exact ⟨fun eq => eq ▸ hs.1, fun hv => (hs.2 t hv).symm⟩
  have parts (P : Finset V) : (P ∩ D).card = ∑ t, (P ∩ layer t).card := by
    have maps : ((P ∩ D : Finset V) : Set V).MapsTo own (Finset.univ : Finset T) :=
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise maps]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    ext v
    simp only [Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨⟨hp,hd⟩,ht⟩; exact ⟨hp,(own_iff hd t).mp ht⟩
    · rintro ⟨hp,ht⟩; exact ⟨⟨hp,hsub t ht⟩,(own_iff (hsub t ht) t).mpr ht⟩
  have split (P : Finset V) : (P ∩ (F ∪ D)).card = (P ∩ F).card + (P ∩ D).card := by
    have he : P ∩ (F ∪ D) = (P ∩ F) ∪ (P ∩ D) := by ext; simp only [Finset.mem_inter,Finset.mem_union]; tauto
    rw [he, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ hv hw => Finset.disjoint_left.mp hFD (Finset.mem_inter.mp hv).2 (Finset.mem_inter.mp hw).2))]
  have ht : (∑ t, (matchedTerminalPairs e f (layer t)).card) =
      ((Finset.univ.map e) ∩ D).card + ((Finset.univ.map f) ∩ D).card := by
    simp_rw [(fun t => (matchedTerminalPairs_spec e f F D hFD hprotect (layer t) (hsub t)).1 :
      ∀ t, (matchedTerminalPairs e f (layer t)).card = _)]
    rw [Finset.sum_add_distrib,← parts,← parts]
  have total := freePairPool_protected_count e f (F ∪ D) hprotect
  rw [split,split] at total
  omega

/-- Construct the physical split set and both singleton-slot bijections
from the exact integer quotas. The complement has precisely the total of
the sample orders; no additional availability or cardinality bound on
split indices has to be supplied. -/
theorem realize_router_reservations (e f : I ↪ V) (F D : Finset V)
    (hFD : Disjoint F D) (hprotect : ∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D))
    (layer : T → Finset V) (hsub : ∀ t, layer t ⊆ D)
    (howner : ∀ v ∈ D, ∃! t, v ∈ layer t) (plus minus residual free : T → ℕ) :
    let fA := ((Finset.univ.map e) ∩ F).card
    let fB := ((Finset.univ.map f) ∩ F).card
    let q := (∑ t, plus t) - fB
    let S := freePairPool e f (F ∪ D)
    (∑ t, plus t) + fA = (∑ t, minus t) + fB →
    (∑ t, residual t) = fB + q - ∑ t, plus t →
    (∑ t, free t) + fA + fB + (∑ t, (matchedTerminalPairs e f (layer t)).card) + q = Fintype.card I →
    ∃ Q : Finset I, Q ⊆ S ∧ Q.card = q ∧ (S \ Q).card = ∑ t, free t ∧
      Nonempty ((Σ t, Fin (plus t) ⊕ Fin (residual t)) ≃ ↥(matchedSingletonPool e f F Q)) ∧
      Nonempty ((Σ t, Fin (minus t) ⊕ Fin (residual t)) ≃ ↥(matchedSingletonPool f e F Q)) := by
  intro fA fB q S hb hr htotal
  have hc := protected_pool_terminal_accounting e f F D hFD hprotect layer hsub howner
  change S.card + fA + fB + _ = Fintype.card I at hc
  obtain ⟨Q,hQ,hq⟩ := Finset.exists_subset_card_eq (show q ≤ S.card by omega)
  have hdiff := Finset.card_sdiff_add_card_eq_card hQ
  have slots := realize_paired_singleton_slots e f F D Q plus minus residual hprotect hQ hb hq (by rwa [hq])
  exact ⟨Q,hQ,hq,by omega,slots.1,slots.2.1⟩

end
end DenseVTSpanning
