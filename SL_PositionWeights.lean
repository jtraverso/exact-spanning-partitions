module

public import SL_RectanglePositions

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {S : Finset V} {q : ℕ}

def positionPins (j : RectanglePosition S q) : Finset V :=
  insert j.2.2.val (insert j.2.1.val (Finset.univ.image (fun i => (j.1 i).val)))

/-- Repeated positions, including either boundary inside the witness, are
charged only once. -/
theorem positionPins_card (j : RectanglePosition S q) : (positionPins j).card ≤ q+2 := by
  let T := Finset.univ.image (fun i => (j.1 i).val)
  have hT : T.card ≤ q := by simpa [T] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Fin q))) (f := fun i => (j.1 i).val))
  have hb := Finset.card_insert_le j.2.1.val T
  have ha := Finset.card_insert_le j.2.2.val (insert j.2.1.val T)
  change (insert j.2.2.val (insert j.2.1.val T)).card ≤ q+2
  omega

theorem position_mark_stable (j : RectanglePosition S q) (u p : Equiv.Perm V)
    (h : Agrees (positionPins j) u p) : p j.2.2.val = u j.2.2.val :=
  h _ (Finset.mem_insert_self _ _)

theorem positionColumnPrefix_stable (M : V → V → ℝ) (j : RectanglePosition S q)
    (u p : Equiv.Perm V) (h : Agrees (positionPins j) u p) :
    positionColumnPrefix M j p = positionColumnPrefix M j u := by
  have ht : (fun i => p (j.1 i).val) = (fun i => u (j.1 i).val) := by
    funext i
    exact h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  have hb : p j.2.1.val = u j.2.1.val :=
    h _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  unfold positionColumnPrefix
  rw [ht,hb]

theorem positionRowPrefix_stable (M : V → V → ℝ) (j : RectanglePosition S q)
    (u p : Equiv.Perm V) (h : Agrees (positionPins j) u p) :
    positionRowPrefix M j p = positionRowPrefix M j u := by
  unfold positionRowPrefix
  rw [positionColumnPrefix_stable M j u p h, position_mark_stable j u p h]

end
end DenseVTSpanning.PermutationSampling
