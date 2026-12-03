module

public import SL_JointLayerTails
public import SL_SamplingBudget

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Partition a finite free pool into unequal prescribed sizes. Each group
may have its own two oriented incidence matrices and its own fixed anchors.
Both rectangle tests and all row and anchor bounds hold on each same group. -/
theorem simultaneous_good_layers {V I : Type*} [Fintype V] [LinearOrder V] [Nonempty V] [Fintype I]
    (A : I → Type*) [∀ i, Fintype (A i)] (sizes : I → ℕ)
    (M : I → Bool → V → V → ℝ) (anchor : ∀ i, Bool → A i → V → ℝ)
    (g β τ a K : ℝ) (hg1 : g ≤ 1) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (q : ℕ) (hq : 0 < q) (hqcost : 16/(q : ℝ) ≤ β/16)
    (hsource : ∀ i, JointLayerSource (M i) (anchor i) g β τ a K)
    (hsize : ∀ i, JointLayerSize (sizes i) q g β a)
    (htotal : ∑ i, sizes i = Fintype.card V)
    (κ : ℝ) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hlll : ∀ i, (2/κ)*Real.log (8/κ) ≤ (sizes i : ℝ))
    (hbudget : ∀ i, jointLayerFailureBound (sizes i) (Fintype.card (A i)) q g β a ≤
      Real.exp (-(κ*(sizes i : ℝ)))) :
    ∃ W : I → Finset V,
      (∀ i, (W i).card = sizes i ∧ JointLayerGood (M i) (anchor i) (W i) g β τ a K) ∧
      ∀ v, ∃! i, v ∈ W i := by
  classical
  let bad (i : I) (W : Finset V) := ¬ JointLayerGood (M i) (anchor i) W g β τ a K
  obtain ⟨W,hW,hcover⟩ := simultaneous_unequal_samples_of_inclusions sizes bad htotal κ hk hk1 hlll
    (fun i v => by
      let e : (Σ j, Fin (sizes j)) ≃ V := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, htotal])
      let S := Finset.univ.image (fun x : Fin (sizes i) => e ⟨i,x⟩)
      have hS : S.card = sizes i := by
        have hinj : Function.Injective (fun x : Fin (sizes i) => e ⟨i,x⟩) := by
          intro x y h
          exact Fin.ext (congrArg (fun z : Σ j, Fin (sizes j) => z.2.val) (e.injective h))
        simp [S, Finset.card_image_of_injective _ hinj]
      change uniformInclusionMass (sizes i) v (bad i) ≤ _
      apply le_trans _ (hbudget i)
      rw [← hS]
      exact included_joint_layer_failure (M i) (anchor i) S v g β τ a K hg1 hb hbg hgt
        ha ha1 q hq hqcost (hsource i) (hS.symm ▸ hsize i))
  exact ⟨W,fun i => ⟨(hW i).1,not_not.mp (hW i).2⟩,hcover⟩

end
end DenseVTSpanning.PermutationSampling
