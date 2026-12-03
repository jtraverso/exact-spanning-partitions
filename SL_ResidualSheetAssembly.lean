module

public import SL_ResidualTerminalPairs

@[expose] public section
namespace DenseVTSpanning
open scoped Classical BigOperators
noncomputable section
variable {I V T : Type*} [DecidableEq V]

/-- A finite indexed family partitions its physical pool, allowing empty layers. -/
def SheetPoolPartition (P : Finset V) (layer : T → Finset V) : Prop :=
  (∀ t, layer t ⊆ P) ∧ ∀ v ∈ P, ∃! t, v ∈ layer t

private theorem partition_join {P Q : Finset V} {A B : T → Finset V}
    (hA : SheetPoolPartition P A) (hB : SheetPoolPartition Q B) (h : Disjoint P Q) :
    SheetPoolPartition (P ∪ Q) (fun t => A t ∪ B t) ∧
    ∀ t, (A t ∪ B t).card = (A t).card + (B t).card := by
  have dis (t : T) : Disjoint (A t) (B t) := Finset.disjoint_left.mpr
    (fun _ hl hr => Finset.disjoint_left.mp h (hA.1 t hl) (hB.1 t hr))
  refine ⟨⟨fun t => Finset.union_subset_union (hA.1 t) (hB.1 t),?_⟩,
    fun t => Finset.card_union_of_disjoint (dis t)⟩
  intro v hv
  rcases Finset.mem_union.mp hv with hl|hr
  · obtain ⟨t,ht,hu⟩ := hA.2 v hl
    refine ⟨t,Finset.mem_union_left _ ht,?_⟩
    intro i hi
    exact (Finset.mem_union.mp hi).elim (hu i)
      (fun hb => (Finset.disjoint_left.mp h hl (hB.1 i hb)).elim)
  · obtain ⟨t,ht,hu⟩ := hB.2 v hr
    refine ⟨t,Finset.mem_union_right _ ht,?_⟩
    intro i hi
    exact (Finset.mem_union.mp hi).elim
      (fun ha => (Finset.disjoint_left.mp h (hA.1 i ha) hr).elim) (hu i)

private theorem partition_proj [DecidableEq I] (e : I ↪ V) {P : Finset I} {A : T → Finset I}
    (h : SheetPoolPartition P A) : SheetPoolPartition (P.map e) (fun t => (A t).map e) := by
  refine ⟨fun t => Finset.map_subset_map.mpr (h.1 t),?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
  simpa only [Finset.mem_map'] using h.2 i hi

def sheetSlotEmbedding {P : Finset V} {X : T → Type*} (E : (Σ t, X t) ≃ ↥P) (t : T) : X t ↪ V where
  toFun x := (E ⟨t,x⟩).val
  inj' := by
    intro x y h
    have he : E ⟨t,x⟩ = E ⟨t,y⟩ := Subtype.ext h
    have hh := E.injective he
    cases hh
    rfl

/-- Realize all singleton slots with a given first index as one physical set. -/
def sheetSlotGroup {P : Finset V} {X : T → Type*} [∀ t, Fintype (X t)]
    (E : (Σ t, X t) ≃ ↥P) (t : T) : Finset V := Finset.univ.map (sheetSlotEmbedding E t)

private theorem slot_partition {P : Finset V} {X : T → Type*} [∀ t, Fintype (X t)]
    (E : (Σ t, X t) ≃ ↥P) : SheetPoolPartition P (sheetSlotGroup E) := by
  constructor
  · intro t v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
    exact (E ⟨t,x⟩).property
  · intro v hv
    obtain ⟨⟨t,x⟩,he⟩ := E.surjective ⟨v,hv⟩
    have hval : (E ⟨t,x⟩).val = v := congrArg Subtype.val he
    refine ⟨t,Finset.mem_map.mpr ⟨x,Finset.mem_univ _,hval⟩,?_⟩
    intro t' ht
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp ht
    have h : E ⟨t',y⟩ = E ⟨t,x⟩ := Subtype.ext (hy.trans hval.symm)
    exact congrArg Sigma.fst (E.injective h)

/-- After the sampler partitions the intact indices, assemble terminal
pairs, signed and balanced singleton slots, and samples on a physical
sheet. Every survivor is covered once, with exact per-layer sizes. -/
theorem assemble_paired_surviving_sheet [Fintype I] [DecidableEq I]
    (e f : I ↪ V) (F D : Finset V) (Q : Finset I)
    (hFD : Disjoint F D) (hprotect : ∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D))
    (hQ : Q ⊆ freePairPool e f (F ∪ D))
    (layer : T → Finset V) (hD : SheetPoolPartition D layer)
    (extra residual : T → ℕ)
    (E : (Σ t, Fin (extra t) ⊕ Fin (residual t)) ≃ ↥(matchedSingletonPool e f F Q))
    (sample : T → Finset I) (hW : SheetPoolPartition (freePairPool e f (F ∪ D) \ Q) sample) :
    let term := fun t => (matchedTerminalPairs e f (layer t)).map e
    let physical := fun t => term t ∪ sheetSlotGroup E t ∪ (sample t).map e
    SheetPoolPartition ((Finset.univ.map e) \ F) physical ∧
    ∀ t, (physical t).card = (matchedTerminalPairs e f (layer t)).card +
      extra t + residual t + (sample t).card := by
  intro term physical
  obtain ⟨uni,hts,hti,hsi⟩ := survivor_matched_sheet_partition e f F D Q hFD hprotect hQ
  have partitionT : SheetPoolPartition (matchedTerminalPairs e f D)
      (fun t => matchedTerminalPairs e f (layer t)) := by
    refine ⟨?_,matchedTerminalPairs_unique e f F D hprotect layer hD.1 hD.2⟩
    intro t i hi
    rcases Finset.mem_union.mp hi with he|hf
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD.1 t (Finset.mem_filter.mp he).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD.1 t (Finset.mem_filter.mp hf).2⟩)
  obtain ⟨hAB,cAB⟩ := partition_join (partition_proj e partitionT) (slot_partition E) hts
  have hci : Disjoint ((matchedTerminalPairs e f D).map e ∪ matchedSingletonPool e f F Q)
      ((freePairPool e f (F ∪ D) \ Q).map e) := by
    apply Finset.disjoint_left.mpr
    intro v hv hi
    exact (Finset.mem_union.mp hv).elim (fun ht => Finset.disjoint_left.mp hti ht hi)
      (fun hs => Finset.disjoint_left.mp hsi hs hi)
  obtain ⟨hp,cp⟩ := partition_join hAB (partition_proj e hW) hci
  refine ⟨uni.symm ▸ hp,?_⟩
  intro t
  change (term t ∪ sheetSlotGroup E t ∪ (sample t).map e).card = _
  rw [cp t,cAB t]
  simp only [Finset.card_map,sheetSlotGroup,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc]

end
end DenseVTSpanning
