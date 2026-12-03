module

public import SL_RectangleReconstruction
public import SL_RectangleRestriction

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I]

def incidenceMatrix (R : I → I → Prop) [DecidableRel R] (u v : I) : ℝ :=
  if R u v then 1 else 0

theorem incidenceMatrix_unit (R : I → I → Prop) [DecidableRel R] (x y : I) :
    0 ≤ incidenceMatrix R x y ∧ incidenceMatrix R x y ≤ 1 := by
  unfold incidenceMatrix
  split <;> norm_num

/-- Incidence counting and the weighted sample test have exactly the same mass. -/
theorem weighted_incidence_card (R : I → I → Prop) [DecidableRel R] (X Y : Finset I) :
    weightedRectangle (incidenceMatrix R) X Y = ((rectangleEdges R X Y).card : ℝ) := by
  have h : (rectangleEdges R X Y).card =
      ∑ x ∈ X, ∑ y ∈ Y, if R x y then (1 : ℕ) else 0 := by
    simp only [rectangleEdges, Finset.card_filter]
    exact Finset.sum_product X Y (fun z : I × I => if R z.1 z.2 then (1 : ℕ) else 0)
  rw [h]
  simp only [weightedRectangle, incidenceMatrix, Nat.cast_sum, apply_ite, Nat.cast_one,
    Nat.cast_zero]

/-- Both orientations on the same, possibly overlapping, sample. The second
test uses the column window of the two-sided incidence hypothesis. -/
theorem weighted_tests_of_twoSided (R : I → I → Prop) [DecidableRel R] (Z : Finset I)
    (hz : 0 < Z.card) (g b τ : ℝ) (h : TwoSidedRectangle R Z Z g b τ) :
    WeightedRectangleTest (incidenceMatrix R) Z g b τ ∧
    WeightedRectangleTest (fun x y => incidenceMatrix R y x) Z g b τ := by
  have hm : (0 : ℝ) < Z.card := Nat.cast_pos.mpr hz
  have test (X Y : Finset I) (hx : X ⊆ Z) (hy : Y ⊆ Z)
      (hlo : τ ≤ (X.card : ℝ)/Z.card) (hhi : (X.card : ℝ)/Z.card ≤ 1-τ)
      (hxy : 1-g ≤ (X.card : ℝ)/Z.card + (Y.card : ℝ)/Z.card) :
      b ≤ weightedRectangle (incidenceMatrix R) X Y / (Z.card : ℝ)^2 ∧
      b ≤ weightedRectangle (incidenceMatrix R) Y X / (Z.card : ℝ)^2 := by
    have hmid := And.intro ((le_div_iff₀ hm).mp hlo) ((div_le_iff₀ hm).mp hhi)
    rw [← add_div] at hxy
    have hnear := (le_div_iff₀ hm).mp hxy
    have hrev : (1-g)*(Z.card : ℝ) ≤ (Y.card : ℝ)+X.card := by simpa [add_comm] using hnear
    constructor
    · apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
      rw [weighted_incidence_card]
      exact h.2 X hx Y hy (Or.inl hmid) hnear
    · apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
      rw [weighted_incidence_card]
      exact h.2 Y hy X hx (Or.inr hmid) hrev
  constructor
  · exact fun X hx Y hy hlo hhi hxy => (test X Y hx hy hlo hhi hxy).1
  · intro X hx Y hy hlo hhi hxy
    have htrans : weightedRectangle (fun x y => incidenceMatrix R y x) X Y =
        weightedRectangle (incidenceMatrix R) Y X := Finset.sum_comm
    rw [htrans]
    exact (test X Y hx hy hlo hhi hxy).2

variable {U W : Type*} [DecidableEq U] [DecidableEq W] [Fintype I] [Nonempty I]

/-- The two separately projected free pools may occupy different physical
sides. Edge faults and the omitted matching diagonal are counted before the
population is identified with its common index type. -/
theorem faulted_pool_weighted_tests
    (R fault : U → W → Prop) [DecidableRel R] (diagonal : U → Option W)
    (A : Finset U) (B : Finset W) (e : I ↪ U) (f : I ↪ W)
    (ha : Finset.univ.map e ⊆ A) (hb : Finset.univ.map f ⊆ B)
    (g b τ : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb0 : 0 ≤ b)
    (ht : 0 ≤ τ) (ht1 : τ ≤ 1/4) (hkeep : (1-g/4)*(A.card : ℝ) ≤ Fintype.card I)
    (j : ℕ) (hf : ∀ u ∈ Finset.univ.map e,
      ((Finset.univ.map f).filter (fun v => R u v ∧ fault u v)).card ≤ j)
    (hcost : ((j:ℝ)+1)*(A.card : ℝ) ≤ b*(A.card : ℝ)^2/2)
    (hrect : TwoSidedRectangle R A B g b τ) :
    let M := incidenceMatrix (fun u v => survivingRectangleRelation R fault diagonal (e u) (f v))
    WeightedRectangleTest M Finset.univ (g/2) (b/2) (2*τ) ∧
    WeightedRectangleTest (fun x y => M y x) Finset.univ (g/2) (b/2) (2*τ) := by
  have hres := rectangle_restrict_faults R fault diagonal A B (Finset.univ.map e)
    (Finset.univ.map f) ha hb (by simp) g b τ hg hg1 hb0 ht ht1 (by simpa using hkeep)
    j hf hcost hrect
  have hp := rectangle_pullback (survivingRectangleRelation R fault diagonal) e f
    Finset.univ Finset.univ (g/2) (b/2) (2*τ) hres
  exact weighted_tests_of_twoSided _ _ (by simpa only [Finset.card_univ] using (Fintype.card_pos : 0 < Fintype.card I)) _ _ _ hp

end
end DenseVTSpanning
