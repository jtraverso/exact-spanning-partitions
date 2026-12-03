module

public import SL_JointLayerGood
public import SL_PositionUnion

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped BigOperators Classical
noncomputable section
variable {V A : Type*} [Fintype V] [LinearOrder V] [Nonempty V] [Fintype A]

private theorem degrees_on_image (M : Bool → V → V → ℝ) (anchor : Bool → A → V → ℝ)
    (S : Finset V) (p : Equiv.Perm V) (a K : ℝ) :
    let row := fun (i : Bool × (↥S ⊕ A)) =>
      Sum.elim (fun v : ↥S => M i.1 (p v.val)) (anchor i.1) i.2
    layerDegreesGood M anchor (S.image p) a K ↔
      ¬ ∃ i, (∑ x ∈ S, row i (p x)) < S.card*(a/2) ∨
        S.card*((K+1)*a) < ∑ x ∈ S, row i (p x) := by
  dsimp only
  have hrow (w : V → ℝ) : layerDegreeRange (S.image p) a K w ↔
      ¬ ((∑ x ∈ S, w (p x)) < S.card*(a/2) ∨ S.card*((K+1)*a) < ∑ x ∈ S, w (p x)) := by
    rw [layerDegreeRange,Finset.sum_image (fun _ _ _ _ h => p.injective h),
      Finset.card_image_of_injective _ p.injective,not_or]
    simp only [not_lt]
  constructor
  · rintro hg ⟨⟨b,x|x⟩,hb⟩
    · exact (hrow _).mp ((hg b).1 _ (Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩)) hb
    · exact (hrow _).mp ((hg b).2 x) hb
  · intro h b
    constructor
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (hrow _).mpr (fun hbad => h ⟨(b,Sum.inl ⟨x,hx⟩),hbad⟩)
    · intro y
      exact (hrow _).mpr (fun hbad => h ⟨(b,Sum.inr y),hbad⟩)

private theorem three_failures_le (D : Finset V) (t : Equiv.Perm V)
    (P Q R : Equiv.Perm V → Prop) :
    pinnedMass D t (fun p => ¬ (P p ∧ Q p ∧ R p)) ≤
      pinnedMass D t (fun p => ¬ P p) + pinnedMass D t (fun p => ¬ Q p) +
      pinnedMass D t (fun p => ¬ R p) := by
  have hz : pinnedMass D t (fun _ => False) = 0 := by
    simp [pinnedMass,Fintype.card_subtype]
  simpa only [and_true,not_true_eq_false,hz,add_zero] using
    pinnedMass_not_four_le D t P Q R (fun _ => True)

/-- A single subset has the two rectangle properties and every sampled or
anchor degree bound, with the stated conditional failure probability. -/
theorem included_joint_layer_failure (M : Bool → V → V → ℝ) (anchor : Bool → A → V → ℝ)
    (S : Finset V) (v : V) (g β τ a K : ℝ)
    (hg1 : g ≤ 1) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (q : ℕ) (hq : 0 < q)
    (hqcost : 16/(q : ℝ) ≤ β/16)
    (hsource : JointLayerSource M anchor g β τ a K) (hsize : JointLayerSize S.card q g β a) :
    uniformInclusionMass S.card v (fun W => ¬ JointLayerGood M anchor W g β τ a K) ≤
      jointLayerFailureBound S.card (Fintype.card A) q g β a := by
  classical
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hsize.pos
  rw [uniform_inclusion_eq_pinned_sample S u v hu]
  let D : Finset V := {u}
  let t := Equiv.swap u v
  let W (p : Equiv.Perm V) := S.image p
  let T (b : Bool) (p : Equiv.Perm V) := WeightedRectangleTest (M b) (W p) (g/2) (β/64) (2*τ)
  let H (p : Equiv.Perm V) := layerDegreesGood M anchor (W p) a K
  have hrect (b : Bool) := sampled_rectangle_failure_explicit (M b) D S t
    (hsource.matrix_nonneg b) (hsource.matrix_le_one b) g β τ hg1 hb hbg hgt q hq hqcost
    (hsource.rectangles b) hsize.pos (by simp [D]) hsize.size_cost hsize.mass_cost
  have hdeg := pinned_graph_layer_degrees D S t M anchor a K ha ha1
    hsource.matrix_nonneg hsource.matrix_le_one hsource.anchor_nonneg hsource.anchor_le_one
    hsource.matrix_lower hsource.matrix_upper hsource.anchor_lower hsource.anchor_upper
    (by simp only [D,Finset.card_singleton,Nat.cast_one]; linarith only [hsize.degree_cost])
  have hpred : (fun p => ¬ H p) = (fun p : Equiv.Perm V =>
      ∃ i : Bool × (↥S ⊕ A),
        let row := Sum.elim (fun x : ↥S => M i.1 (p x.val)) (anchor i.1) i.2
        (∑ x ∈ S, row (p x)) < S.card*(a/2) ∨ S.card*((K+1)*a) < ∑ x ∈ S, row (p x)) := by
    funext p
    exact propext ((not_congr (degrees_on_image M anchor S p a K)).trans not_not)
  have hbad : pinnedMass D t (fun p => ¬ H p) ≤
      4*((S.card : ℝ)+Fintype.card A)*Real.exp (-(S.card : ℝ)*a^2/128) := by
    rw [hpred]
    exact hdeg
  have h := (three_failures_le D t (T false) (T true) H).trans
    (add_le_add (add_le_add (hrect false) (hrect true)) hbad)
  exact h.trans_eq (by unfold jointLayerFailureBound; ring)

end
end DenseVTSpanning.PermutationSampling
