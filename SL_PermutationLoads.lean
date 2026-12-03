module

public import SL_DependenceBudget
public import SL_PermutationLLL

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
open PermutationSampling
noncomputable section

/-- Bound the total weight at each position and each value, then obtain a
single actual bijection that avoids all bad partial assignments. -/
theorem permutation_avoidance_of_bounded_loads {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] (dom : I → Finset V) (val : I → Equiv.Perm V) (x : I → ℝ)
    (κ U : ℝ) (hU : 0 ≤ U) (hsmall : U ≤ κ / 8)
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, x i ≤ 1/2)
    (hw : ∀ i, x i = Real.exp (κ * ((dom i).card : ℝ) / 2) *
      ((Fintype.card {p : Equiv.Perm V // Agrees (dom i) (val i) p} : ℝ) /
        Fintype.card (Equiv.Perm V)))
    (hpos : ∀ a, (∑ i ∈ Finset.univ.filter (fun i => a ∈ dom i), x i) ≤ U)
    (hval : ∀ b, (∑ i ∈ Finset.univ.filter (fun i => b ∈ (dom i).image (val i)), x i) ≤ U) :
    ∃ p : Equiv.Perm V, ∀ i, ¬ Agrees (dom i) (val i) p := by
  classical
  let range (i : I) := (dom i).image (val i)
  let meet (i j : I) := (∃ a ∈ dom i, a ∈ dom j) ∨ (∃ b ∈ range i, b ∈ range j)
  let N (i : I) := Finset.univ.filter (fun j => i ≠ j ∧ meet i j)
  refine permutation_local_lemma dom val N ?_ x hx (fun i => lt_of_le_of_lt (hh i) (by norm_num)) ?_
  · intro i j hne hn a ha b hb
    have hnm : ¬ meet i j := fun hm => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hm⟩)
    constructor
    · intro hab
      exact (hnm (Or.inl ⟨a,ha,by simpa only [hab] using hb⟩)).elim
    · intro hab
      exact (hnm (Or.inr ⟨val i a, Finset.mem_image.mpr ⟨a,ha,rfl⟩,
        Finset.mem_image.mpr ⟨b,hb,hab.symm⟩⟩)).elim
  · exact lll_product_of_support_loads Finset.univ N dom range _ x (fun i => (dom i).card)
      κ U (fun _ => Finset.subset_univ _) hx hh hw hU hsmall (fun _ => le_rfl)
      (fun _ => Finset.card_image_le) (fun _ _ hj => (Finset.mem_filter.mp hj).2.2)
      hpos hval

end
end DenseVTSpanning
