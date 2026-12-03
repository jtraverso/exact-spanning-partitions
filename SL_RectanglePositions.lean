module

public import SL_RankedWitness
public import SL_PinCoarsening

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The tuple can repeat positions. The two extra coordinates name a column
boundary and either a row boundary or a single marked row. -/
abbrev RectanglePosition (S : Finset V) (q : ℕ) :=
  (Fin q → ↥S) × (↥S × ↥S)

def positionColumnPrefix (D : V → V → ℝ) {S : Finset V} {q : ℕ}
    (j : RectanglePosition S q) (p : Equiv.Perm V) : Finset V :=
  rankedPrefix Finset.univ (witnessSampleMean D (fun i => p (j.1 i).val)) (p j.2.1.val)

def positionRowPrefix (D : V → V → ℝ) {S : Finset V} {q : ℕ}
    (j : RectanglePosition S q) (p : Equiv.Perm V) : Finset V :=
  rankedPrefix Finset.univ (rectangleRowMean D (positionColumnPrefix D j p) (Fintype.card V))
    (p j.2.2.val)

def PositionComparisons (D : V → V → ℝ) (g β : ℝ) {S : Finset V} {q : ℕ}
    (j : RectanglePosition S q) (p : Equiv.Perm V) : Prop :=
  let W := S.image p
  let B := positionColumnPrefix D j p
  let u := rectangleRowMean D B (Fintype.card V)
  let A := positionRowPrefix D j p
  let x := p j.2.2.val
  |(A.card : ℝ)/Fintype.card V - ((W ∩ A).card : ℝ)/W.card| ≤ g/8 ∧
  |(B.card : ℝ)/Fintype.card V - ((W ∩ B).card : ℝ)/W.card| ≤ g/8 ∧
  u x ≤ 2*(∑ y ∈ B ∩ W, D x y)/W.card + β/64 ∧
  weightedRectangle D A B / (Fintype.card V : ℝ)^2 ≤
       2*(∑ x ∈ A ∩ W, u x)/W.card + β/64

/-- All subset rectangles follow from tests indexed only by sample positions.
The row check for any x reuses the second boundary slot. -/
theorem rectangles_of_position_comparisons
    (D : V → V → ℝ) (S : Finset V) (p : Equiv.Perm V)
    (h0 : ∀ x y, 0 ≤ D x y) (h1 : ∀ x y, D x y ≤ 1)
    (g β τ : ℝ) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (q : ℕ) (hq : 0 < q) (hcost : 16/(q : ℝ) ≤ β/16)
    (hsource : WeightedRectangleTest D Finset.univ g β τ)
    (htests : ∀ j : RectanglePosition S q, PositionComparisons D g β j p) :
    WeightedRectangleTest D (S.image p) (g/2) (β/64) (2*τ) := by
  classical
  apply weighted_sample_rectangles_of_fixed_comparisons D Finset.univ (S.image p)
    (Finset.subset_univ _) h0 h1 g β τ hb hbg hgt q hq hcost hsource
  intro t ht b hbW a haW
  have repr (y : V) (hy : y ∈ S.image p) : ∃ z : ↥S, p z.val = y := by
    obtain ⟨v,hv,h⟩ := Finset.mem_image.mp hy
    exact ⟨⟨v,hv⟩,h⟩
  choose ti hti using fun i => repr (t i) (ht i)
  obtain ⟨ib,hib⟩ := repr b hbW
  obtain ⟨ia,hia⟩ := repr a haW
  let j (z : ↥S) : RectanglePosition S q := (ti,ib,z)
  have e (z : ↥S) := htests (j z)
  simp only [PositionComparisons, positionRowPrefix, positionColumnPrefix, j, hti, hib] at e
  simp only [Finset.card_univ]
  have ea := e ia
  rw [hia] at ea
  refine ⟨ea.1, ea.2.1, ?_, ea.2.2.2⟩
  intro x hx
  obtain ⟨ix,hix⟩ := repr x hx
  simpa only [hix] using (e ix).2.2.1

/-- A fixed-tuple estimate transfers to every tested rectangle on every
permutation stratum, with exactly s^(q+2) terms in the union bound. -/
theorem rectangle_failure_of_position_bounds
    (D : V → V → ℝ) (S pins : Finset V) (t : Equiv.Perm V)
    (h0 : ∀ x y, 0 ≤ D x y) (h1 : ∀ x y, D x y ≤ 1)
    (g β τ : ℝ) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (q : ℕ) (hq : 0 < q) (hcost : 16/(q : ℝ) ≤ β/16)
    (hsource : WeightedRectangleTest D Finset.univ g β τ) (b : ℝ)
    (hpos : ∀ j : RectanglePosition S q, pinnedMass pins t
        (fun p => ¬ PositionComparisons D g β j p) ≤ b) :
    pinnedMass pins t (fun p => ¬ WeightedRectangleTest D (S.image p) (g/2) (β/64) (2*τ)) ≤
      (S.card : ℝ)^(q+2)*b := by
  classical
  let E (j : RectanglePosition S q) (p : Equiv.Perm V) := ¬ PositionComparisons D g β j p
  have sub : Finset.univ.filter (fun p => Agrees pins t p ∧
        ¬ WeightedRectangleTest D (S.image p) (g/2) (β/64) (2*τ)) ⊆
      Finset.univ.filter (fun p => Agrees pins t p ∧ ∃ j, E j p) := by
    intro p hp
    obtain ⟨_,hpin,hbad⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpin,?_⟩
    by_contra h
    exact hbad (rectangles_of_position_comparisons D S p h0 h1 g β τ hb hbg hgt q hq hcost
      hsource (fun j => by by_contra hbadj; exact h ⟨j,hbadj⟩))
  have mono : pinnedMass pins t (fun p => ¬ WeightedRectangleTest D (S.image p) (g/2) (β/64) (2*τ)) ≤
      pinnedMass pins t (fun p => ∃ j, E j p) := by
    unfold pinnedMass
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simp only [Fintype.card_subtype]
    exact_mod_cast Finset.card_le_card sub
  have hsum := (mono.trans (pinnedMass_union pins t E)).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpos j))
  have hj : Fintype.card (RectanglePosition S q) = S.card^(q+2) := by
    simp [RectanglePosition, pow_add, pow_two, Fintype.card_fun, mul_assoc]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hj, Nat.cast_pow] using hsum

end
end DenseVTSpanning.PermutationSampling
