module

public import SL_RankedComparisonTails
public import SL_IncludedPosition
public import SL_BlockUniform

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

/-- Probability of a property under a uniform fixed-size subset containing a
given population vertex. -/
def uniformInclusionMass (s : ℕ) (v : V) (B : Finset V → Prop) : ℝ :=
  (Fintype.card {U : SizedBlockSubset V s // B U.val ∧ v ∈ U.val} : ℝ) /
    Fintype.card {U : SizedBlockSubset V s // v ∈ U.val}

/-- Ordinary uniform subsets conditioned on containing v are exactly images
of a permutation with one coordinate fixed. The event is an arbitrary
property of the unordered subset. -/
theorem uniform_inclusion_eq_pinned_sample (S : Finset V) (a v : V) (ha : a ∈ S)
    (B : Finset V → Prop) :
    uniformInclusionMass S.card v B =
    pinnedMass {a} (Equiv.swap a v) (fun p => B (S.image p)) := by
  classical
  unfold uniformInclusionMass
  refine (block_uniform_containing_mass S B v).symm.trans ((block_inclusion_pin_mass S a v ha B).trans ?_)
  have he (p : Equiv.Perm V) : Agrees {a} (Equiv.swap a v) p ↔ p a = v := by
    simp [Agrees]
  unfold pinnedMass
  apply congrArg₂ (fun x y : ℕ => (x : ℝ)/(y : ℝ))
  · exact Fintype.card_congr ((Equiv.refl (Equiv.Perm V)).subtypeEquiv
      (fun p => (he p).symm.and Iff.rfl))
  · exact Fintype.card_congr ((Equiv.refl (Equiv.Perm V)).subtypeEquiv (fun p => (he p).symm))

set_option maxHeartbeats 2000000 in
/-- Inclusion estimate in the fixed-size unordered subset space used by the
unequal-size sampling lemma, for every compulsory population value. -/
theorem included_rectangle_failure_explicit
    (M : V → V → ℝ) (S : Finset V) (v : V)
    (h0 : ∀ u y, 0 ≤ M u y) (h1 : ∀ u y, M u y ≤ 1)
    (g β τ : ℝ) (hg1 : g ≤ 1) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (q : ℕ) (hq : 0 < q) (hqcost : 16/(q : ℝ) ≤ β/16)
    (hsource : WeightedRectangleTest M Finset.univ g β τ)
    (hs : 0 < S.card) (hcostg : ((q+3 : ℕ) : ℝ) ≤ S.card*(g/16))
    (hcostb : ((q+3 : ℕ) : ℝ) ≤ S.card*(β/256)) :
    uniformInclusionMass S.card v (fun U => ¬ WeightedRectangleTest M U (g/2) (β/64) (2*τ)) ≤
      (S.card : ℝ)^(q+2)*(4*Real.exp (-(S.card : ℝ)*g^2/2048) +
        2*Real.exp (-(S.card : ℝ)*β/256)) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hs
  rw [uniform_inclusion_eq_pinned_sample S a v ha]
  exact sampled_rectangle_failure_explicit M {a} S (Equiv.swap a v) h0 h1 g β τ hg1 hb hbg hgt
    q hq hqcost hsource hs (by simp) hcostg hcostb

end
end DenseVTSpanning.PermutationSampling
