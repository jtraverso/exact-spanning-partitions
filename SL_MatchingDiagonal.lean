module

public import SL_MatchedFreePool

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- The missing loop in the graph of matched pairs lifts to the edge joining
the two endpoints of the same index. Outside the row projection it omits
nothing. -/
def matchingDiagonal {I W : Type*} (e f : I ↪ W) (u : W) : Option W :=
  if h : ∃ i, e i = u then some (f (Classical.choose h)) else none

theorem matchingDiagonal_at {I W : Type*} (e f : I ↪ W) (i : I) :
    matchingDiagonal e f (e i) = some (f i) := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  simp only [matchingDiagonal,dif_pos h,e.injective (Classical.choose_spec h)]

theorem matchingDiagonal_injective {I W : Type*} [DecidableEq W] (e f : I ↪ W) (x y z : W)
    (hx : z ∈ (matchingDiagonal e f x).toFinset)
    (hy : z ∈ (matchingDiagonal e f y).toFinset) : x = y := by
  have repr (u : W) (hu : z ∈ (matchingDiagonal e f u).toFinset) : ∃ i, e i = u ∧ f i = z := by
    by_cases h : ∃ i, e i = u
    · obtain ⟨i,rfl⟩ := h
      rw [matchingDiagonal_at] at hu
      exact ⟨i,rfl, (show z = f i by simpa using hu).symm⟩
    · simp [matchingDiagonal,h] at hu
  obtain ⟨i,hi,hiz⟩ := repr x hx
  obtain ⟨j,hj,hjz⟩ := repr y hy
  exact hi.symm.trans ((congrArg e (f.injective (hiz.trans hjz.symm))).trans hj)

/-- The physical omission agrees exactly with removal of loops on the
matched index graph, including when the two physical projections overlap. -/
theorem matchingDiagonal_omits_iff {I W : Type*} [DecidableEq W] (e f : I ↪ W) (i j : I) :
    f j ∈ (matchingDiagonal e f (e i)).toFinset ↔ j=i := by
  rw [matchingDiagonal_at]
  simp

end
end DenseVTSpanning
