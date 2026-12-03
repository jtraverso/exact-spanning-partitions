module

public import SL_SplitMatchingOrders
public import SL_ResidualQuotas

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]

/-- Indices of physical pairs whose specified projection hits a given set. -/
def matchedHit (e : I ↪ V) (F : Finset V) : Finset I :=
  Finset.univ.filter (fun i => e i ∈ F)

theorem matchedHit_card (e : I ↪ V) (F : Finset V) :
    (matchedHit e F).card = ((Finset.univ.map e) ∩ F).card := by
  have h : (matchedHit e F).map e = (Finset.univ.map e) ∩ F := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,
        (Finset.mem_filter.mp hi).2⟩
    · intro hv
      obtain ⟨hm,hF⟩ := Finset.mem_inter.mp hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF⟩,rfl⟩
  rw [← h,Finset.card_map]

/-- On the first sheet the unpaired surviving vertices are mates of faults
on the other sheet and endpoints of deliberately split free pairs. -/
def matchedSingletonPool (e f : I ↪ V) (F : Finset V) (Q : Finset I) : Finset V :=
  ((matchedHit f F) ∪ Q).map e

/-- Exact size, provenance and avoidance for one physical singleton pool. -/
theorem matchedSingletonPool_spec (e f : I ↪ V) (F D : Finset V) (Q : Finset I)
    (hprotect : ∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D))
    (hQ : Q ⊆ freePairPool e f (F ∪ D)) :
    (matchedSingletonPool e f F Q).card = ((Finset.univ.map f) ∩ F).card + Q.card ∧
    Disjoint (matchedSingletonPool e f F Q) (F ∪ D) ∧
    ∀ v, v ∈ matchedSingletonPool e f F Q ↔ ∃ i, e i = v ∧ (f i ∈ F ∨ i ∈ Q) := by
  have hdis : Disjoint (matchedHit f F) Q := by
    apply Finset.disjoint_left.mpr
    intro i hi hq
    exact ((freePairPool_endpoints _ _ _ _).mp (hQ hq)).2
      (Finset.mem_union_left _ (Finset.mem_filter.mp hi).2)
  refine ⟨?_,?_,?_⟩
  · rw [matchedSingletonPool,Finset.card_map,Finset.card_union_of_disjoint hdis,matchedHit_card]
  · apply Finset.disjoint_left.mpr
    intro v hv hFD
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    rcases Finset.mem_union.mp hi with hi|hi
    · exact hprotect i ⟨hFD,Finset.mem_union_left _ (Finset.mem_filter.mp hi).2⟩
    · exact ((freePairPool_endpoints _ _ _ _).mp (hQ hi)).1 hFD
  · intro v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
      refine ⟨i,rfl,?_⟩
      rcases Finset.mem_union.mp hi with h | h
      · exact Or.inl (Finset.mem_filter.mp h).2
      · exact Or.inr h
    · rintro ⟨i,rfl,h⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_union.mpr (h.imp
        (fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) id),rfl⟩

/-- Allocate all actual fault mates and split endpoints. Each equivalence
uses its physical vertices exactly once. The `inl` slots realize the signed
quotas, and the `inr` slots on opposite sides with the same layer and index
form the balanced leftover pairs (they need not be graph edges). -/
theorem realize_paired_singleton_slots {T : Type*} [Fintype T]
    (e f : I ↪ V) (F D : Finset V) (Q : Finset I) (plus minus residual : T → ℕ)
    (hprotect : ∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D))
    (hQ : Q ⊆ freePairPool e f (F ∪ D)) :
    let fA := ((Finset.univ.map e) ∩ F).card
    let fB := ((Finset.univ.map f) ∩ F).card
    (∑ t, plus t) + fA = (∑ t, minus t) + fB →
    Q.card = (∑ t, plus t) - fB → (∑ t, residual t) = fB + Q.card - ∑ t, plus t →
    let A := matchedSingletonPool e f F Q
    let B := matchedSingletonPool f e F Q
    Nonempty ((Σ t, Fin (plus t) ⊕ Fin (residual t)) ≃ ↥A) ∧
    Nonempty ((Σ t, Fin (minus t) ⊕ Fin (residual t)) ≃ ↥B) ∧
    Disjoint A (F ∪ D) ∧ Disjoint B (F ∪ D) := by
  intro fA fB hbal hq hr A B
  have hQs : Q ⊆ freePairPool f e (F ∪ D) := by
    intro i hi
    exact (freePairPool_endpoints _ _ _ _).mpr
      ((freePairPool_endpoints _ _ _ _).mp (hQ hi)).symm
  obtain ⟨hcA,hdA,_⟩ := matchedSingletonPool_spec e f F D Q hprotect hQ
  obtain ⟨hcB,hdB,_⟩ := matchedSingletonPool_spec f e F D Q (fun i h => hprotect i h.symm) hQs
  have sums := paired_residual_quotas fA fB (∑ t, plus t) (∑ t, minus t) hbal
  change (∑ t, plus t)-fB = (∑ t, minus t)-fA ∧ _ at sums
  change A.card = fB + Q.card at hcA
  change B.card = fA + Q.card at hcB
  have hA : (∑ t, plus t) + ∑ t, residual t = A.card := by omega
  have hB : (∑ t, minus t) + ∑ t, residual t = B.card := by omega
  refine ⟨⟨Fintype.equivOfCardEq ?_⟩,⟨Fintype.equivOfCardEq ?_⟩,hdA,hdB⟩
  · simpa only [Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin,Finset.sum_add_distrib,
      Fintype.card_coe] using hA
  · simpa only [Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin,Finset.sum_add_distrib,
      Fintype.card_coe] using hB

end
end DenseVTSpanning
