module

public import SL_RectangleReconstruction
public import SL_FiniteTails

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]

/-- Ordered positions compute the same masked sum as the intersection of
the set of values with the unordered sample. -/
theorem masked_position_sum (A S : Finset V) (p : Equiv.Perm V) (w : V → ℝ) :
    (∑ j ∈ S, if p j ∈ A then w (p j) else 0) = ∑ y ∈ A ∩ S.image p, w y := by
  classical
  have hset : (S.image p).filter (fun y => y ∈ A) = A ∩ S.image p := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_inter]
    exact and_comm
  calc
    _ = ∑ y ∈ S.image p, if y ∈ A then w y else 0 := by
      rw [Finset.sum_image]
      intro a _ b _ h
      exact p.injective h
    _ = _ := by rw [← Finset.sum_filter,hset]

private theorem masked_population_mean (A : Finset V) (w : V → ℝ) :
    populationMean (fun y => if y ∈ A then w y else 0) = (∑ y ∈ A, w y)/(Fintype.card V : ℝ) := by
  unfold populationMean
  have hset : Finset.univ.filter (fun y => y ∈ A) = A := by ext; simp
  rw [← Finset.sum_filter,hset]

/-- Indicator weights test the cardinality comparison, including samples with
all population values. -/
theorem rectangle_size_indicators (A S : Finset V) (p : Equiv.Perm V) :
    populationMean (fun x => if x ∈ A then (1 : ℝ) else 0) =
        (A.card : ℝ)/Fintype.card V ∧
    (∑ j ∈ S, if p j ∈ A then (1 : ℝ) else 0) = ((S.image p ∩ A).card : ℝ) := by
  constructor
  · simpa using masked_population_mean A (fun _ => 1)
  · simpa [Finset.inter_comm A (S.image p)] using masked_position_sum A S p (fun _ => 1)

/-- A fixed physical row is tested by the original entries masked to the
population prefix. Both expressions use precisely the normalisation in the
sampled rectangle reconstruction. -/
theorem rectangle_row_indicators (D : V → V → ℝ) (B S : Finset V)
    (p : Equiv.Perm V) (x : V) :
    populationMean (fun y => if y ∈ B then D x y else 0) =
        rectangleRowMean D B (Fintype.card V) x ∧
    (∑ j ∈ S, if p j ∈ B then D x (p j) else 0) =
        ∑ y ∈ B ∩ S.image p, D x y :=
  ⟨masked_population_mean B (D x),masked_position_sum B S p (D x)⟩

/-- Masking the normalised row means to the row prefix gives the physical
rectangle mass divided by the square of the population order. -/
theorem rectangle_mass_indicators (D : V → V → ℝ) (A B S : Finset V)
    (p : Equiv.Perm V) :
    let u := rectangleRowMean D B (Fintype.card V)
    populationMean (fun x => if x ∈ A then u x else 0) =
        weightedRectangle D A B / (Fintype.card V : ℝ)^2 ∧
    (∑ j ∈ S, if p j ∈ A then u (p j) else 0) = ∑ x ∈ A ∩ S.image p, u x := by
  dsimp only
  refine ⟨?_,masked_position_sum A S p _⟩
  rw [masked_population_mean]
  simp only [rectangleRowMean,weightedRectangle,← Finset.sum_div,div_div,pow_two]

/-- The population row means of a [0,1]-valued physical matrix are valid
bounded weights for both the conditional and ordinary concentration lemmas. -/
theorem rectangle_row_mean_unit (D : V → V → ℝ) (B : Finset V)
    (h0 : ∀ x y, 0 ≤ D x y) (h1 : ∀ x y, D x y ≤ 1) (x : V) :
    0 ≤ rectangleRowMean D B (Fintype.card V) x ∧
      rectangleRowMean D B (Fintype.card V) x ≤ 1 := by
  unfold rectangleRowMean
  have hm : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hb : (B.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ B
  refine ⟨div_nonneg (Finset.sum_nonneg (fun y _ => h0 x y)) hm.le, (div_le_iff₀ hm).mpr ?_⟩
  have hsum : (∑ y ∈ B, D x y) ≤ (B.card : ℝ) := by
    simpa using (Finset.sum_le_sum (s := B) (fun y _ => h1 x y))
  simpa using hsum.trans hb

end
end DenseVTSpanning
