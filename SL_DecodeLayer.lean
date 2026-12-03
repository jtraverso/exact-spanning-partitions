module

public import SL_JointLayerGood
public import SL_FreePoolRectangles

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- The two sampled weighted tests imply the graph's two-sided incidence
property, including the window on the column side. -/
theorem twoSided_of_weighted_tests (R : V → V → Prop) [DecidableRel R]
    (S : Finset V) (hs : 0 < S.card) (g β τ : ℝ)
    (hrow : WeightedRectangleTest (incidenceMatrix R) S g β τ)
    (hcol : WeightedRectangleTest (fun x y => incidenceMatrix R y x) S g β τ) :
    TwoSidedRectangle R S S g β τ := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hs
  have middle {w : ℝ} (hw : τ*S.card ≤ w ∧ w ≤ (1-τ)*S.card) :
      τ ≤ w/S.card ∧ w/S.card ≤ 1-τ :=
    ⟨(le_div_iff₀ hpos).mpr hw.1,(div_le_iff₀ hpos).mpr hw.2⟩
  refine ⟨rfl,?_⟩
  intro X hx Y hy hm hnear
  have hn : 1-g ≤ (X.card : ℝ)/S.card + (Y.card : ℝ)/S.card := by
    rw [← add_div]
    exact (le_div_iff₀ hpos).mpr hnear
  rw [← weighted_incidence_card R X Y]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).mp
  rcases hm with hm|hm
  · exact hrow X hx Y hy (middle hm).1 (middle hm).2 hn
  · have h := hcol Y hy X hx (middle hm).1 (middle hm).2 (by rwa [add_comm])
    have ht : weightedRectangle (fun x y => incidenceMatrix R y x) Y X =
        weightedRectangle (incidenceMatrix R) X Y := Finset.sum_comm
    rwa [ht] at h

/-- A sampled degree bound for an indicator is the cardinality bound on
the actual neighbours in the selected subset, also for a fixed anchor. -/
theorem degreeRange_iff_neighbor_count (S : Finset V) (r : V → Prop) [DecidablePred r]
    (a K : ℝ) : PermutationSampling.layerDegreeRange S a K (fun v => if r v then 1 else 0) ↔
      S.card*(a/2) ≤ ((S.filter r).card : ℝ) ∧
        ((S.filter r).card : ℝ) ≤ S.card*((K+1)*a) := by
  have he : (∑ v ∈ S, if r v then (1:ℝ) else 0) = ((S.filter r).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  simp only [PermutationSampling.layerDegreeRange,he]

end
end DenseVTSpanning
