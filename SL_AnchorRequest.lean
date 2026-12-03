module

public import SL_AnchorData

@[expose] public section

/-! Compatibility of the ordinary E12d request obtained by opening the marked
gaps. All new endpoints are actual neighbours chosen on surviving edges. -/
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section

variable {n k h : ℕ} {G J : SimpleGraph (V n)} {F : Finset (V n)} {L : ℕ}

private theorem anchor_terminals_rows (R : Request n k) :
    Terminals R = (List.ofFn (fun i : Fin k => i)).flatMap (fun i => anchorRow (R.ends i)) := by
  have he : List.ofFn R.ends = (List.ofFn (fun i : Fin k => i)).map R.ends := by
    simp only [List.map_ofFn,Function.comp_def]
  unfold Terminals
  rw [he,List.flatMap_map] <;> rfl

private theorem anchor_refined_mem (A : AnchorRequest n k h) (b : Fin h → V n)
    {i : Fin k} {v : V n} (hv : v ∈ anchorRow ((anchorRefined A b).ends i)) :
    v ∈ anchorOriginalRow A i ∨ ∃ j, A.slot j = i ∧ b j = v := by
  by_cases hi : ∃ j, A.slot j = i
  · obtain ⟨j, rfl⟩ := hi
    simp only [anchorRefined_mark, anchorRow, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | hv
    · exact Or.inr ⟨j,rfl,hv.symm⟩
    · exact Or.inl (by simp [hv])
  · exact Or.inl (by simpa only [anchorRefined_other A b i hi, anchorOriginalRow_other A i hi]
        using hv)

private theorem anchor_refined_nodup (A : AnchorRequest n k h) (b : Fin h → V n)
    (hc : AnchorCompatible G F L A) (hb : Function.Injective b)
    (fresh : ∀ j, b j ∉ anchorFixed A) : (Terminals (anchorRefined A b)).Nodup := by
  rw [anchor_terminals_rows,List.nodup_flatMap]
  constructor
  · intro i _
    by_cases hi : ∃ j, A.slot j = i
    · obtain ⟨j,rfl⟩ := hi
      have hd : b j ≠ A.root (A.next j) :=
        fun he => fresh j (he.symm ▸ anchor_root_mem_fixed A (A.next j))
      simp [anchorRow, hd]
    · simpa only [anchorRefined_other A b i hi, anchorOriginalRow_other A i hi]
        using hc.uniqueWithin i
  · apply List.pairwise_ofFn.mpr
    intro i j hlt v hvi hvj
    rcases anchor_refined_mem A b hvi with hvi | ⟨u,hu,eu⟩ <;>
      rcases anchor_refined_mem A b hvj with hvj | ⟨w,hw,ew⟩
    · exact hc.uniqueAcross i j (ne_of_lt hlt) hvi hvj
    · exact fresh w (ew.symm ▸ anchor_mem_fixed A hvi)
    · exact fresh u (eu.symm ▸ anchor_mem_fixed A hvj)
    · have eq : u = w := hb (eu.trans ew.symm)
      exact (ne_of_lt hlt) (hu.symm.trans ((congrArg A.slot eq).trans hw))

private theorem anchor_refined_balance (A : AnchorRequest n k h) (b : Fin h → V n)
    (hc : AnchorCompatible G F L A) (good : ∀ j, GoodEdge G J F (A.root j) (b j))
    (s : V n → Bool) (hs : Colouring G s) :
    (∑ i, EndpointSign (anchorRefined A b) s i) = 2 * Imbalance F s := by
  let diff (i : Fin k) := EndpointSign (anchorRefined A b) s i - EndpointSign A.base s i
  let marks := Finset.univ.map A.slot
  have hz (i : Fin k) (hi : i ∉ marks) : diff i = 0 := by
    have hp : ¬ ∃ j, A.slot j = i := by
      rintro ⟨j,rfl⟩
      exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    simp [diff,EndpointSign,anchorRefined_other A b i hp]
  have hdiff (j : Fin h) : diff (A.slot j) = -Sign (s (A.root j)) + Sign (s (A.root (A.next j))) := by
    have hne : s (A.root j) ≠ s (b j) := hs _ _ (good j).2.2.1
    have he : Sign (s (b j)) = -Sign (s (A.root j)) := by
      cases h₁ : s (b j) <;> cases h₂ : s (A.root j) <;> simp_all [Sign]
    simp [diff,EndpointSign,hc.marked,he]
  have total : (∑ i, diff i) = 0 := calc
    _ = ∑ i ∈ marks, diff i :=
      (Finset.sum_subset (Finset.subset_univ marks) (fun i _ hi => hz i hi)).symm
    _ = ∑ j, (-Sign (s (A.root j)) + Sign (s (A.root (A.next j)))) := by
      change (∑ i ∈ Finset.univ.map A.slot, diff i) = _
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun j _ => hdiff j)
    _ = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Equiv.sum_comp A.next (fun j => Sign (s (A.root j)))]
      exact neg_add_cancel _
  change (∑ i, (EndpointSign (anchorRefined A b) s i - EndpointSign A.base s i)) = 0 at total
  rw [Finset.sum_sub_distrib] at total
  exact (sub_eq_zero.mp total).trans (hc.balance s hs)

theorem anchorRefined_compatible (A : AnchorRequest n k h) (b : Fin h → V n)
    (hc : AnchorCompatible G F L A) (hb : Function.Injective b)
    (fresh : ∀ j, b j ∉ anchorFixed A) (good : ∀ j, GoodEdge G J F (A.root j) (b j)) :
    Compatible G F L (anchorRefined A b) := by
  refine ⟨hc.positive,hc.minOrder,hc.total,anchor_refined_nodup A b hc hb fresh,?_,?_⟩
  · intro v hv
    rw [anchor_terminals_rows] at hv
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hv
    rcases anchor_refined_mem A b hi with hf | ⟨j,_,rfl⟩
    · exact hc.fixedSafe _ (anchor_mem_fixed A hf)
    · exact (good j).2.1
  · intro s hs
    refine ⟨?_,anchor_refined_balance A b hc good s hs⟩
    intro i
    by_cases hi : ∃ j, A.slot j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [anchorRefined_mark]
      change A.base.order (A.slot j) % 2 = 0 ↔ s (b j) ≠ s (A.root (A.next j))
      rw [hc.markedParity s hs j]
      have hne : s (A.root j) ≠ s (b j) := hs _ _ (good j).2.2.1
      cases h₁ : s (A.root j) <;> cases h₂ : s (b j) <;>
        cases h₃ : s (A.root (A.next j)) <;> simp_all
    · rw [anchorRefined_other A b i hi]
      exact hc.ordinaryParity s hs i hi

end
end DenseVTSpanning
