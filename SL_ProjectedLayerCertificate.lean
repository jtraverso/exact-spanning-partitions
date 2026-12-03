module

public import SL_DecodeLayer
public import SL_PhysicalLayerSource

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
open PermutationSampling
noncomputable section

private theorem projected_rows {P Q : Type*} [DecidableEq P] [DecidableEq Q] (h : P → Q → Prop) [DecidableRel h]
    (A : Finset P) (B : Finset Q) :
    (rectangleEdges h A B).card = ∑ a ∈ A, (B.filter (h a)).card := by
  simp only [rectangleEdges, Finset.card_filter]
  exact Finset.sum_product A B (fun z : P × Q => if h z.1 z.2 then (1:ℕ) else 0)

private theorem mapped_count {U V E F : Type*} [DecidableEq U] [DecidableEq V]
    [DecidableEq E] [DecidableEq F] (R : E → F → Prop) [DecidableRel R]
    (e : U ↪ E) (f : V ↪ F) (X : Finset U) (Y : Finset V) :
    (rectangleEdges R (X.map e) (Y.map f)).card =
      (rectangleEdges (fun u v => R (e u) (f v)) X Y).card := by
  rw [projected_rows,projected_rows,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.filter_map,Finset.card_map,Function.comp_def] <;> rfl

private theorem preimage_map_subset {I Q : Type*} [DecidableEq I] [DecidableEq Q] (S : Finset I) (a : I ↪ Q) (T : Finset Q) (ht : T ⊆ S.map a) :
    (S.filter (fun i => a i ∈ T)).map a = T := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp hi).2
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (ht hv)
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hv⟩,rfl⟩

/-- Transport every pair of physical subsets back to its unique index
subsets. The maps on the two sides need only be injective. -/
theorem rectangle_pushforward {I U V : Type*} [DecidableEq I] [DecidableEq U] [DecidableEq V]
    (R : U → V → Prop) [DecidableRel R] (e : I ↪ U) (f : I ↪ V)
    (S : Finset I) (g β τ : ℝ)
    (h : TwoSidedRectangle (fun u v => R (e u) (f v)) S S g β τ) :
    TwoSidedRectangle R (S.map e) (S.map f) g β τ := by
  refine ⟨by simp,?_⟩
  intro X hx Y hy hmid hnear
  let X' := S.filter (fun i => e i ∈ X)
  let Y' := S.filter (fun i => f i ∈ Y)
  have hX : X'.map e = X := preimage_map_subset S e X hx
  have hY : Y'.map f = Y := preimage_map_subset S f Y hy
  rw [← hX,← hY] at hmid hnear ⊢
  simp only [Finset.card_map] at hmid hnear ⊢
  rw [mapped_count]
  exact h.2 X' (Finset.filter_subset _ _) Y' (Finset.filter_subset _ _) hmid hnear

/-- Degree tested on physical vertices, including external anchors. -/
def neighborCountRange {U : Type*} (S : Finset U) (r : U → Prop) [DecidablePred r]
    (a K : ℝ) : Prop :=
  S.card*(a/2) ≤ ((S.filter r).card : ℝ) ∧
    ((S.filter r).card : ℝ) ≤ S.card*((K+1)*a)

private theorem degree_to_mapped {I U : Type*} [DecidableEq I] [DecidableEq U]
    (S : Finset I) (f : I ↪ U) (r : U → Prop) [DecidablePred r] (a K : ℝ)
    (h : layerDegreeRange S a K (fun i => if r (f i) then 1 else 0)) :
    neighborCountRange (S.map f) r a K := by
  have hd := (degreeRange_iff_neighbor_count S (fun i => r (f i)) a K).mp h
  simpa only [neighborCountRange, Finset.filter_map,Finset.card_map,Function.comp_def] using hd

/-- A sampled certificate on matching indices yields the rectangle property
on the two physical images and actual neighbour counts at every sample
vertex and every prescribed anchor. -/
theorem projected_layer_certificate {n : ℕ} {I Z : Type*}
    [Fintype I] [LinearOrder I] (G J : SimpleGraph (V n))
    (diagonal : V n → Option (V n)) (e f : I ↪ V n) (left right : Z → V n)
    (S : Finset I) (hs : 0 < S.card) (g β τ a K : ℝ)
    (h : JointLayerGood (poolOrientedWeight G J diagonal e f e f)
      (poolOrientedWeight G J diagonal e f left right) S g β τ a K) :
    let R := survivingRectangleRelation G.Adj J.Adj diagonal
    TwoSidedRectangle R (S.map e) (S.map f) (g/2) (β/64) (2*τ) ∧
    (∀ u, u ∈ S.map e ∨ u ∈ Set.range left → neighborCountRange (S.map f) (R u) a K) ∧
    (∀ v, v ∈ S.map f ∨ v ∈ Set.range right →
      neighborCountRange (S.map e) (fun u => R u v) a K) := by
  let R := survivingRectangleRelation G.Adj J.Adj diagonal
  have htest := twoSided_of_weighted_tests (fun u v => R (e u) (f v)) S hs (g/2) (β/64) (2*τ)
    h.1 h.2.1
  refine ⟨rectangle_pushforward R e f S _ _ _ htest,?_,?_⟩
  · intro u hu
    apply degree_to_mapped S f
    rcases hu with hm|⟨z,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
      exact (h.2.2 false).1 i hi
    · exact (h.2.2 false).2 z
  · intro v hv
    apply degree_to_mapped S e
    rcases hv with hm|⟨z,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hm
      exact (h.2.2 true).1 i hi
    · exact (h.2.2 true).2 z

end
end DenseVTSpanning
