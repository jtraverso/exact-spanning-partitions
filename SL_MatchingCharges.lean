module

public import SL_ZeroLossMatching
public import SL_Incidence

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

private theorem matching_degree {n : ℕ} (M : SimpleGraph (V n))
    (hm : ∀ x y z, M.Adj x y → M.Adj x z → y = z) (x : V n) :
    M.degree x = if x ∈ matchedVertices M then 1 else 0 := by
  classical
  by_cases h : ∃ y, M.Adj x y
  · obtain ⟨y, hy⟩ := h
    have hmem : x ∈ matchedVertices M := by simpa [matchedVertices] using (Exists.intro y hy)
    have he : M.neighborFinset x = {y} := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hz => hm x z y hz hy, fun hzy => hzy ▸ hy⟩
    simp [SimpleGraph.degree, he, hmem]
  · have hmem : x ∉ matchedVertices M := by simpa [matchedVertices] using h
    have he : M.neighborFinset x = ∅ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      exact fun hy => h ⟨y, hy⟩
    simp [SimpleGraph.degree, he, hmem]

/-- Each prescribed edge charges exactly two surviving vertices. -/
theorem matching_fault_card {n : ℕ} {G J M : SimpleGraph (V n)} {F : Finset (V n)}
    (edges : ∀ x y, M.Adj x y → GoodEdge G J F x y)
    (hm : ∀ x y z, M.Adj x y → M.Adj x z → y = z) :
    (F ∪ matchedVertices M).card = F.card + 2*(EdgePairs M).card := by
  classical
  have hd : Disjoint F (matchedVertices M) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hmx
    obtain ⟨y, hy⟩ := (show ∃ y, M.Adj x y by simpa [matchedVertices] using hmx)
    exact (edges x y hy).1 hx
  have sumw := edgePairs_sum_end_weights M (fun _ => (1:ℤ))
  have hcount : (∑ x : V n, (M.degree x : ℤ)) = ((matchedVertices M).card : ℤ) := by
    simp_rw [matching_degree M hm]
    simpa using (show (∑ x : V n, if x ∈ matchedVertices M then (1:ℤ) else 0) =
        ((matchedVertices M).card : ℤ) by rw [← Finset.sum_filter]; simp)
  have hx : ((EdgePairs M).card : ℤ)*2 = ((matchedVertices M).card : ℤ) := by
    simpa [hcount] using sumw
  rw [Finset.card_union_of_disjoint hd]
  congr 1
  exact_mod_cast (by linarith only [hx] : ((matchedVertices M).card : ℤ) = 2*((EdgePairs M).card:ℤ))

/-- Deleting endpoint pairs of surviving edges leaves every proper two-color
imbalance unchanged. -/
theorem matching_fault_imbalance {n : ℕ} {G J M : SimpleGraph (V n)} {F : Finset (V n)}
    (edges : ∀ x y, M.Adj x y → GoodEdge G J F x y)
    (hm : ∀ x y z, M.Adj x y → M.Adj x z → y = z) (s : V n → Bool) (hs : Colouring G s) :
    Imbalance (F ∪ matchedVertices M) s = Imbalance F s := by
  classical
  have sumw := edgePairs_sum_end_weights M (fun x => Sign (s x))
  have cancel : (∑ e ∈ EdgePairs M, (Sign (s e.1) + Sign (s e.2))) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have hmxy : M.Adj e.1 e.2 := (Finset.mem_filter.mp he).2.2
    have hd := hs _ _ (edges _ _ hmxy).2.2.1
    cases h1 : s e.1 <;> cases h2 : s e.2 <;> simp_all [Sign]
  have diff : Imbalance F s - Imbalance (F ∪ matchedVertices M) s =
      ∑ x : V n, (M.degree x : ℤ)*Sign (s x) := by
    rw [Imbalance, Imbalance, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [matching_degree M hm x]
    by_cases hx : x ∈ matchedVertices M
    · obtain ⟨y, hy⟩ := (show ∃ y, M.Adj x y by simpa [matchedVertices] using hx)
      simp [hx, (edges x y hy).1]
    · by_cases hf : x ∈ F <;> simp [hx, hf]
  omega

end
end DenseVTSpanning
