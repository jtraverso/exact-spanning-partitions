module

public import SL_ComponentTerminals
public import SL_ResidualSheetAssembly

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- Group the physical connector ends and original path terminals first by
component and then into one protected set D. The local block count remains
the exact number of terminal-incident matching indices on that block. -/
theorem component_matched_terminal_groups {n t L : ℕ} {G : SimpleGraph (V n)}
    {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (z : Fin t → PhysicalConnectorType G P → ℕ) (out : PhysicalConnectorCopies G P z × Bool ↪ V n)
    (hR : Compatible G F L R)
    (hout : ∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧
      out w ∉ F ∪ (Terminals R).toFinset) :
    let localSet := componentBlockTerminals z out R
    let layer := fun i => Finset.univ.biUnion (localSet i)
    let D := Finset.univ.biUnion layer
    Disjoint F D ∧ SheetPoolPartition D layer ∧
    ∀ (b : Fin P.r) (I : Type) [Fintype I] [DecidableEq I] (e f : I ↪ V n),
      Disjoint (Finset.univ.map e) (Finset.univ.map f) →
      (Finset.univ.map e) ∪ (Finset.univ.map f) =
        Finset.univ.filter (fun u => P.block u = b) →
      (∀ k, ¬ (e k ∈ F ∪ D ∧ f k ∈ F ∪ D)) →
      ∀ i, (matchedTerminalPairs e f (layer i)).card = (localSet i b).card := by
  intro localSet layer D
  obtain ⟨_,loc,sep⟩ := component_block_terminals_spec z out hR hout
  have layerMem (i : Fin t) (v : V n) : v ∈ layer i ↔ ∃ b, v ∈ localSet i b := by
    simp [layer]
  have totalMem (v : V n) : v ∈ D ↔ ∃ i, v ∈ layer i := by simp [D]
  have avoid : Disjoint F D := by
    apply Finset.disjoint_left.mpr
    intro v hf hd
    obtain ⟨i,hi⟩ := (totalMem v).mp hd
    obtain ⟨b,hb⟩ := (layerMem i v).mp hi
    exact (loc i b v hb).2 hf
  have part : SheetPoolPartition D layer := by
    refine ⟨fun i v hi => (totalMem v).mpr ⟨i,hi⟩,?_⟩
    intro v hv
    obtain ⟨i,hi⟩ := (totalMem v).mp hv
    refine ⟨i,hi,?_⟩
    intro j hj
    by_contra hij
    obtain ⟨b,hb⟩ := (layerMem j v).mp hj
    obtain ⟨c,hc⟩ := (layerMem i v).mp hi
    exact Finset.disjoint_left.mp (sep j i hij b c) hb hc
  refine ⟨avoid,part,?_⟩
  intro b I instF instD e f dis cover protect i
  let A := (Finset.univ.map e) ∩ layer i
  let B := (Finset.univ.map f) ∩ layer i
  have separate : Disjoint A B := Finset.disjoint_left.mpr
    (fun _ hv hw => Finset.disjoint_left.mp dis (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hw).1)
  have union_eq : A ∪ B = localSet i b := by
    ext v
    constructor
    · intro hv
      have both : v ∈ (Finset.univ.map e) ∪ (Finset.univ.map f) ∧ v ∈ layer i := by
        rcases Finset.mem_union.mp hv with hl|hr
        · exact ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hl).1,(Finset.mem_inter.mp hl).2⟩
        · exact ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hr).1,(Finset.mem_inter.mp hr).2⟩
      obtain ⟨c,hc⟩ := (layerMem i v).mp both.2
      have he := (loc i c v hc).1
      have hb := (Finset.mem_filter.mp (cover ▸ both.1)).2
      have eq : c = b := he.symm.trans hb
      exact eq ▸ hc
    · intro hv
      have hl := (layerMem i v).mpr ⟨b,hv⟩
      have on : v ∈ (Finset.univ.map e) ∪ (Finset.univ.map f) := by
        rw [cover]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(loc i b v hv).1⟩
      exact (Finset.mem_union.mp on).elim
        (fun he => Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he,hl⟩))
        (fun hf => Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hf,hl⟩))
  have c := (matchedTerminalPairs_spec e f F D avoid protect (layer i) (part.1 i)).1
  change (matchedTerminalPairs e f (layer i)).card = A.card + B.card at c
  exact c.trans ((Finset.card_union_of_disjoint separate).symm.trans (congrArg Finset.card union_eq))

end
end DenseVTSpanning
