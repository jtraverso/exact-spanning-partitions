module

public import SL_AnchorData

@[expose] public section

namespace DenseVTSpanning
open scoped BigOperators Classical

/-- An ordinary path fixes at most two endpoints. A marked gap fixes one
old endpoint and leaves exactly one place for its new neighbour. -/
theorem anchorFixed_bound {n k h : ℕ} (A : AnchorRequest n k h) :
    (anchorFixed A).card + h ≤ 2 * k := by
  classical
  let S : Finset (Fin k) := Finset.univ.image A.slot
  let row := fun i : Fin k => (anchorOriginalRow A i).toFinset
  have hS : S.card = h := by simp [S, Finset.card_image_of_injective _ A.slot.injective]
  have hSlots : (∑ i : Fin k, if i ∈ S then 1 else 0) = h := by
    calc
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i ∈ S), (1 : ℕ) := by
        rw [Finset.sum_filter]
      _ = S.card := by simp
      _ = h := hS
  have hr (i : Fin k) : (row i).card + (if i ∈ S then 1 else 0) ≤ 2 := by
    by_cases hi : i ∈ S
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      simp [hi, row]
    · have hn : ¬ ∃ j, A.slot j = i := by
        rintro ⟨j, rfl⟩
        exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      simp only [hi, if_false, add_zero, row, anchorOriginalRow_other A i hn]
      cases hEnd : A.base.ends i with
      | none => simp [anchorRow]
      | some p =>
        rcases p with ⟨u,v⟩
        by_cases he : u = v <;> simp [anchorRow, he]
  have total : (∑ i : Fin k, ((row i).card + (if i ∈ S then 1 else 0))) ≤
      ∑ _i : Fin k, (2 : ℕ) := Finset.sum_le_sum fun i _ => hr i
  rw [Finset.sum_add_distrib, hSlots] at total
  have cap : (anchorFixed A).card ≤ ∑ i : Fin k, (row i).card := Finset.card_biUnion_le
  simpa [Nat.mul_comm] using (Nat.add_le_add_right cap h).trans total

end DenseVTSpanning
