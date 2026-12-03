module

public import SL_RectangleInclusion
public import SL_AdaptiveDegrees

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped BigOperators Classical
noncomputable section
variable {V A : Type*} [Fintype V] [LinearOrder V]

/-- The two matrices are the directed incidence orientations on one common
index set. Fixed anchors have their own type and use the same sample. -/
structure JointLayerSource (M : Bool → V → V → ℝ) (anchor : Bool → A → V → ℝ)
    (g β τ a K : ℝ) : Prop where
  matrix_nonneg : ∀ b x y, 0 ≤ M b x y
  matrix_le_one : ∀ b x y, M b x y ≤ 1
  anchor_nonneg : ∀ b x y, 0 ≤ anchor b x y
  anchor_le_one : ∀ b x y, anchor b x y ≤ 1
  rectangles : ∀ b, WeightedRectangleTest (M b) Finset.univ g β τ
  matrix_lower : ∀ b x, a ≤ populationMean (M b x)
  matrix_upper : ∀ b x, populationMean (M b x) ≤ K*a
  anchor_lower : ∀ b x, a ≤ populationMean (anchor b x)
  anchor_upper : ∀ b x, populationMean (anchor b x) ≤ K*a

def layerDegreeRange (W : Finset V) (a K : ℝ) (w : V → ℝ) : Prop :=
  W.card*(a/2) ≤ ∑ x ∈ W, w x ∧ (∑ x ∈ W, w x) ≤ W.card*((K+1)*a)

def layerDegreesGood (M : Bool → V → V → ℝ) (anchor : Bool → A → V → ℝ)
    (W : Finset V) (a K : ℝ) : Prop :=
  ∀ b, (∀ x ∈ W, layerDegreeRange W a K (M b x)) ∧
    (∀ x, layerDegreeRange W a K (anchor b x))

def JointLayerGood (M : Bool → V → V → ℝ) (anchor : Bool → A → V → ℝ)
    (W : Finset V) (g β τ a K : ℝ) : Prop :=
  WeightedRectangleTest (M false) W (g/2) (β/64) (2*τ) ∧
    WeightedRectangleTest (M true) W (g/2) (β/64) (2*τ) ∧
    layerDegreesGood M anchor W a K

/-- Enumeration for each of the two orientations plus the in/out degree
tests for sampled vertices and all fixed anchors. -/
def jointLayerFailureBound (s A q : ℕ) (g β a : ℝ) : ℝ :=
  2*(s : ℝ)^(q+2)*(4*Real.exp (-(s : ℝ)*g^2/2048) + 2*Real.exp (-(s : ℝ)*β/256))
    + 4*((s : ℝ)+A)*Real.exp (-(s : ℝ)*a^2/128)

structure JointLayerSize (s q : ℕ) (g β a : ℝ) : Prop where
  pos : 0 < s
  size_cost : ((q+3 : ℕ) : ℝ) ≤ s*(g/16)
  mass_cost : ((q+3 : ℕ) : ℝ) ≤ s*(β/256)
  degree_cost : 2 ≤ s*(a/4)

end
end DenseVTSpanning.PermutationSampling
