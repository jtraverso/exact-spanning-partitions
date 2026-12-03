module

public import SL_ReviewSolutionInterface
public import SL_F03Statements

@[expose] public section

/-! Marked cycle gaps use one slot each. The cycles of the prescribed
permutation give their cyclic order and group the gaps into components. -/
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section

variable {n k h : ℕ}

/-- Turn each gap into a path from a fresh neighbour to the next mark. -/
def anchorRefined (A : AnchorRequest n k h) (b : Fin h → V n) : Request n k where
  order := A.base.order
  ends i := if hi : ∃ j, A.slot j = i then some (b hi.choose, A.root (A.next hi.choose))
    else A.base.ends i

@[simp] theorem anchorRefined_mark (A : AnchorRequest n k h) (b : Fin h → V n) (j : Fin h) :
    (anchorRefined A b).ends (A.slot j) = some (b j,A.root (A.next j)) := by
  have hj : ∃ s, A.slot s = A.slot j := ⟨j,rfl⟩
  simp only [anchorRefined, dif_pos hj, A.slot.injective hj.choose_spec]

theorem anchorRefined_other (A : AnchorRequest n k h) (b : Fin h → V n) (i : Fin k)
    (hi : ¬ ∃ j, A.slot j = i) : (anchorRefined A b).ends i = A.base.ends i := by
  simp [anchorRefined,hi]

@[simp] theorem anchorOriginalRow_mark (A : AnchorRequest n k h) (j : Fin h) :
    anchorOriginalRow A (A.slot j) = [A.root (A.next j)] := by
  have hj : ∃ s, A.slot s = A.slot j := ⟨j,rfl⟩
  simp only [anchorOriginalRow, dif_pos hj, A.slot.injective hj.choose_spec]

theorem anchorOriginalRow_other (A : AnchorRequest n k h) (i : Fin k)
    (hi : ¬ ∃ j, A.slot j = i) : anchorOriginalRow A i = anchorRow (A.base.ends i) := by
  simp [anchorOriginalRow,hi]

theorem anchor_mem_fixed (A : AnchorRequest n k h) {v : V n} {i : Fin k}
    (hv : v ∈ anchorOriginalRow A i) : v ∈ anchorFixed A := by
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,List.mem_toFinset.mpr hv⟩

theorem anchor_root_mem_fixed (A : AnchorRequest n k h) (j : Fin h) : A.root j ∈ anchorFixed A := by
  apply anchor_mem_fixed A (i := A.slot (A.next.symm j))
  simp


end
end DenseVTSpanning
