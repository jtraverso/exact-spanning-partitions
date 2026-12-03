module

public import SL_ConditionalPermutation
public import SL_FiniteTails

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any test on a sum over unprescribed positions has exactly the uniform
free-population probability, even after prescribing every value on D. -/
theorem conditional_sample_sum_mass (D : Finset V) (t : Equiv.Perm V)
    (S : Finset (FreePosition D)) (w : V → ℝ) (B : ℝ → Prop) :
    (Fintype.card {p : Equiv.Perm V // Agrees D t p ∧ B (∑ j ∈ S, w (p j.val))} : ℝ) /
        Fintype.card {p : Equiv.Perm V // Agrees D t p} =
      (((Finset.univ : Finset (Equiv.Perm (FreePosition D))).filter
        (fun r => B (∑ j ∈ S, w (t (r j).val)))).card : ℝ) /
        Fintype.card (Equiv.Perm (FreePosition D)) := by
  rw [conditionalPermutation_event_mass D t (fun p => B (∑ j ∈ S, w (p j.val)))]
  apply congrArg (fun n : ℕ => (n : ℝ) / Fintype.card (Equiv.Perm (FreePosition D)))
  rw [Fintype.card_subtype]
  apply congrArg Finset.card
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, conditionalPermutation_symm_free]

/-- Weighted and two-sided additive estimates for the unprescribed sample
positions, uniformly over all actual values of the prescribed partial assignment. -/
theorem conditional_sampling_tails (D : Finset V) [Nonempty (FreePosition D)]
    (t : Equiv.Perm V) (S : Finset (FreePosition D)) (w : V → ℝ)
    (h0 : ∀ v, 0 ≤ w v) (h1 : ∀ v, w v ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ := populationMean (fun j : FreePosition D => w (t j.val))
    let prob := fun (B : ℝ → Prop) =>
      (Fintype.card {p : Equiv.Perm V // Agrees D t p ∧ B (∑ j ∈ S, w (p j.val))} : ℝ) /
        Fintype.card {p : Equiv.Perm V // Agrees D t p}
    prob (fun x => x ≤ (S.card : ℝ)*(μ/2-δ)) ≤ Real.exp (-(S.card : ℝ)*δ) ∧
    prob (fun x => (S.card : ℝ)*(μ+δ) ≤ x) ≤ Real.exp (-(S.card : ℝ)*δ^2/8) ∧
    prob (fun x => x ≤ (S.card : ℝ)*(μ-δ)) ≤ Real.exp (-(S.card : ℝ)*δ^2/8) := by
  let u := fun j : FreePosition D => w (t j.val)
  have hu₀ (j : FreePosition D) : 0 ≤ u j := h0 _
  have hu₁ (j : FreePosition D) : u j ≤ 1 := h1 _
  dsimp only
  constructor
  · exact (conditional_sample_sum_mass D t S w
      (fun x => x ≤ (S.card : ℝ)*(populationMean u/2-δ))).le.trans
        (withoutReplacement_lower_mass u hu₀ hu₁ S δ)
  constructor
  · exact (conditional_sample_sum_mass D t S w
      (fun x => (S.card : ℝ)*(populationMean u+δ) ≤ x)).le.trans
        (withoutReplacement_upper_additive u hu₀ hu₁ S δ hδ hδ1)
  · exact (conditional_sample_sum_mass D t S w
      (fun x => x ≤ (S.card : ℝ)*(populationMean u-δ))).le.trans
        (withoutReplacement_lower_additive u hu₀ hu₁ S δ hδ hδ1)

end
end DenseVTSpanning.PermutationSampling
