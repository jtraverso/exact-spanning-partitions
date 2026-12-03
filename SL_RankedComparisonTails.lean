module

public import SL_AdaptiveWitness
public import SL_PositionWeights
public import SL_RectangleIndicators
public import SL_PositionUnion

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

/-- For one ranked tuple, two absolute size comparisons and two lower mass
comparisons suffice. One compulsory vertex costs one additional pin. -/
theorem pinned_ranked_position_failure
    (M : V → V → ℝ) (pins S : Finset V) (t : Equiv.Perm V)
    (h0 : ∀ u v, 0 ≤ M u v) (h1 : ∀ u v, M u v ≤ 1)
    (g β : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : 0 ≤ β) (hb1 : β ≤ 1)
    (q : ℕ) (j : RectanglePosition S q) (hs : 0 < S.card) (hp : pins.card ≤ 1)
    (hcostg : ((q+3 : ℕ) : ℝ) ≤ S.card*(g/16))
    (hcostb : ((q+3 : ℕ) : ℝ) ≤ S.card*(β/256)) :
    pinnedMass pins t (fun p => ¬ PositionComparisons M g β j p) ≤
      4*Real.exp (-(S.card : ℝ)*g^2/2048) + 2*Real.exp (-(S.card : ℝ)*β/256) := by
  classical
  let R := positionPins j
  let B := positionColumnPrefix M j
  let A := positionRowPrefix M j
  let x (p : Equiv.Perm V) := p j.2.2.val
  let u (p : Equiv.Perm V) := rectangleRowMean M (B p) (Fintype.card V)
  let W (p : Equiv.Perm V) := S.image p
  let s := (S.card : ℝ)
  let aterm := Real.exp (-s*g^2/2048)
  let bterm := Real.exp (-s*β/256)
  have hw (p : Equiv.Perm V) : (W p).card = S.card := Finset.card_image_of_injective _ p.injective
  have hc : ((pins ∪ R).card : ℝ) ≤ ((q+3 : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    have hN := Finset.card_union_le pins R
    have hR := positionPins_card j
    change R.card ≤ q+2 at hR
    omega
  have hB (v p : Equiv.Perm V) (h : Agrees R v p) : B p = B v :=
    positionColumnPrefix_stable M j v p h
  have hA (v p : Equiv.Perm V) (h : Agrees R v p) : A p = A v :=
    positionRowPrefix_stable M j v p h
  have hx (v p : Equiv.Perm V) (h : Agrees R v p) : x p = x v := position_mark_stable j v p h
  let sizeOK (Z : Equiv.Perm V → Finset V) (p : Equiv.Perm V) :=
    |((Z p).card : ℝ)/Fintype.card V - ((W p ∩ Z p).card : ℝ)/s| ≤ g/8
  have sizeBound (Z : Equiv.Perm V → Finset V)
      (hz : ∀ v p, Agrees R v p → Z p = Z v) :
      pinnedMass pins t (fun p => ¬ sizeOK Z p) ≤ 2*aterm := by
    let w (p : Equiv.Perm V) (y : V) := if y ∈ Z p then (1 : ℝ) else 0
    have hstable (v p : Equiv.Perm V) (h : Agrees R v p) : w p = w v := by
      funext y
      dsimp only [w]
      rw [hz v p h]
    have ht := (pinned_witness_comparison_failures pins R S t w hstable
      (fun p y => by dsimp [w]; split <;> norm_num)
      (fun p y => by dsimp [w]; split <;> norm_num)
      g β hg hg1 hb hb1 hs (hc.trans hcostg) (hc.trans hcostb)).1
    have he (p : Equiv.Perm V) := rectangle_size_indicators (Z p) S p
    have hm (p : Equiv.Perm V) : populationMean (w p) = ((Z p).card : ℝ)/Fintype.card V := (he p).1
    have hf (p : Equiv.Perm V) : (∑ y ∈ S, w p (p y)) = ((W p ∩ Z p).card : ℝ) := (he p).2
    simpa only [sizeOK,s,aterm,not_le,hm,hf] using ht
  let rowOK (p : Equiv.Perm V) :=
    u p (x p) ≤ 2*(∑ y ∈ B p ∩ W p, M (x p) y)/s + β/64
  let massOK (p : Equiv.Perm V) :=
    weightedRectangle M (A p) (B p)/(Fintype.card V : ℝ)^2 ≤
      2*(∑ y ∈ A p ∩ W p, u p y)/s + β/64
  have rowBound : pinnedMass pins t (fun p => ¬ rowOK p) ≤ bterm := by
    let w (p : Equiv.Perm V) (y : V) := if y ∈ B p then M (x p) y else 0
    have hstable (v p : Equiv.Perm V) (h : Agrees R v p) : w p = w v := by
      funext y
      dsimp only [w]
      rw [hB v p h,hx v p h]
    have ht := (pinned_witness_comparison_failures pins R S t w hstable
      (fun p y => by dsimp [w]; split <;> first | exact h0 _ _ | norm_num)
      (fun p y => by dsimp [w]; split <;> first | exact h1 _ _ | norm_num)
      g β hg hg1 hb hb1 hs (hc.trans hcostg) (hc.trans hcostb)).2
    have he (p : Equiv.Perm V) := rectangle_row_indicators M (B p) S p (x p)
    have hm (p : Equiv.Perm V) : populationMean (w p) = u p (x p) := (he p).1
    have hf (p : Equiv.Perm V) : (∑ y ∈ S, w p (p y)) = ∑ y ∈ B p ∩ W p, M (x p) y := (he p).2
    simpa only [rowOK,s,bterm,not_le,hm,hf,mul_div_assoc] using ht
  have massBound : pinnedMass pins t (fun p => ¬ massOK p) ≤ bterm := by
    let w (p : Equiv.Perm V) (y : V) := if y ∈ A p then u p y else 0
    have hstable (v p : Equiv.Perm V) (h : Agrees R v p) : w p = w v := by
      funext y
      dsimp only [w,u]
      rw [hA v p h,hB v p h]
    have unit (p : Equiv.Perm V) (y : V) : 0 ≤ u p y ∧ u p y ≤ 1 :=
      rectangle_row_mean_unit M (B p) h0 h1 y
    have ht := (pinned_witness_comparison_failures pins R S t w hstable
      (fun p y => by dsimp only [w]; split <;> first | exact (unit p y).1 | norm_num)
      (fun p y => by dsimp only [w]; split <;> first | exact (unit p y).2 | norm_num)
      g β hg hg1 hb hb1 hs (hc.trans hcostg) (hc.trans hcostb)).2
    have he (p : Equiv.Perm V) := rectangle_mass_indicators M (A p) (B p) S p
    have hm (p : Equiv.Perm V) : populationMean (w p) =
        weightedRectangle M (A p) (B p)/(Fintype.card V : ℝ)^2 := (he p).1
    have hf (p : Equiv.Perm V) : (∑ y ∈ S, w p (p y)) = ∑ y ∈ A p ∩ W p, u p y := (he p).2
    simpa only [massOK,s,bterm,not_le,hm,hf,mul_div_assoc] using ht
  have hbad (p : Equiv.Perm V) :
      PositionComparisons M g β j p ↔ sizeOK A p ∧ sizeOK B p ∧ rowOK p ∧ massOK p := by
    change (_ ∧ _ ∧ _ ∧ _) ↔ _
    simp only [PositionComparisons, sizeOK, rowOK, massOK, hw, W, s, A, B, u, x,
      Finset.card_image_of_injective S p.injective]
  have hu := pinnedMass_not_four_le pins t (sizeOK A) (sizeOK B) rowOK massOK
  have hall := add_le_add (add_le_add (add_le_add (sizeBound A hA) (sizeBound B hB)) rowBound) massBound
  have ratio : pinnedMass pins t (fun p => ¬ PositionComparisons M g β j p) =
      pinnedMass pins t (fun p => ¬ (sizeOK A p ∧ sizeOK B p ∧ rowOK p ∧ massOK p)) := by
    apply congrArg (pinnedMass pins t)
    funext p
    exact propext (not_congr (hbad p))
  rw [ratio]
  exact (hu.trans hall).trans_eq (by dsimp only [s, aterm, bterm]; ring)

/-- Conditional rectangle inheritance for the actual ranked sample.
Witness enumeration costs s^(q+2), independently of the population size. -/
theorem sampled_rectangle_failure_explicit
    (M : V → V → ℝ) (pins S : Finset V) (t : Equiv.Perm V)
    (h0 : ∀ u v, 0 ≤ M u v) (h1 : ∀ u v, M u v ≤ 1)
    (g β τ : ℝ) (hg1 : g ≤ 1) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (q : ℕ) (hq : 0 < q) (hqcost : 16/(q : ℝ) ≤ β/16)
    (hsource : WeightedRectangleTest M Finset.univ g β τ)
    (hs : 0 < S.card) (hp : pins.card ≤ 1)
    (hcostg : ((q+3 : ℕ) : ℝ) ≤ S.card*(g/16))
    (hcostb : ((q+3 : ℕ) : ℝ) ≤ S.card*(β/256)) :
    pinnedMass pins t (fun p => ¬ WeightedRectangleTest M (S.image p) (g/2) (β/64) (2*τ)) ≤
      (S.card : ℝ)^(q+2)*(4*Real.exp (-(S.card : ℝ)*g^2/2048) +
        2*Real.exp (-(S.card : ℝ)*β/256)) :=
  rectangle_failure_of_position_bounds M S pins t h0 h1 g β τ hb hbg hgt q hq hqcost hsource _
    (fun j => pinned_ranked_position_failure M pins S t h0 h1 g β (hb.le.trans hbg) hg1 hb.le
      (hbg.trans hg1) q j hs hp hcostg hcostb)

end
end DenseVTSpanning.PermutationSampling
