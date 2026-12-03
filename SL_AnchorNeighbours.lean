module

public import SL_F03Statements

@[expose] public section

namespace DenseVTSpanning

open scoped Classical

/-- Counting the long pieces pays for all forbidden terminals before routing. -/
theorem anchorNeighbourRoom {n L s t k : ℕ} {α ε : ℝ}
    (ha : 0 ≤ α) (he : ε ≤ α/8) (scale : 16 ≤ α * (L : ℝ))
    (occupy : s * L ≤ n) (slots : t + k ≤ 2 * s) :
    ε * (n : ℝ) + (t : ℝ) + (k : ℝ) ≤ α * (n : ℝ) / 2 := by
  have occ : (s : ℝ) * L ≤ n := by exact_mod_cast occupy
  have sl : (t : ℝ) + k ≤ 2 * s := by exact_mod_cast slots
  have h₁ := mul_le_mul_of_nonneg_left occ ha
  have h₂ := mul_le_mul_of_nonneg_left scale (show 0 ≤ (s : ℝ) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right he (show 0 ≤ (n : ℝ) by positivity)
  nlinarith [mul_nonneg ha (show 0 ≤ (n : ℝ) by positivity)]

/-- Select one distinct surviving internal neighbour for each marked position.
The forbidden set T may include all prescribed endpoints and all marks. -/
theorem selectAnchorNeighbours {I : Type*} [Fintype I] {n : ℕ} {α ε : ℝ}
    {P : Partition n} {G J : SimpleGraph (V n)} {F T : Finset (V n)}
    (w : I → V n) (hp : Admissible α G P) (hb : Budget ε P G F J 0)
    (hs : ∀ i, w i ∉ F)
    (room : ε * (n : ℝ) + (T.card : ℝ) + (Fintype.card I : ℝ) ≤ α * (n : ℝ) / 2) :
    ∃ b : I → V n, Function.Injective b ∧ (∀ i, b i ∉ T) ∧
      (∀ i, GoodEdge G J F (w i) (b i)) ∧ (∀ i, Internal P (w i) (b i)) := by
  classical
  obtain ⟨_, _, _, _, _, ⟨d, _, hd, heq⟩, _⟩ := hp
  obtain ⟨_, jc, hjc, hcost⟩ := hb
  let bad := ((EdgePairs J).filter (fun e => ¬ Internal P e.1 e.2)).card
  have cb : ((F.card + 0 + jc + bad : ℕ) : ℝ) ≤ ε * (n : ℝ) := hcost
  have cap : F.card + jc + T.card + Fintype.card I ≤ d := by
    have cb' : (F.card : ℝ) + jc + bad ≤ ε * (n : ℝ) := by simpa using cb
    have h : (F.card : ℝ) + jc + T.card + Fintype.card I ≤ (d : ℝ) := by
      linarith [show 0 ≤ (bad : ℝ) by positivity]
    exact_mod_cast h
  let near (i : I) := Finset.univ.filter (fun v : V n =>
    G.Adj (w i) v ∧ Internal P (w i) v ∧ ¬ J.Adj (w i) v ∧ v ∉ F ∧ v ∉ T)
  have size (i : I) : Fintype.card I ≤ (near i).card := by
    let core := Finset.univ.filter (fun v : V n => G.Adj (w i) v ∧ Internal P (w i) v)
    let broken := Finset.univ.filter (fun v : V n => J.Adj (w i) v ∧ Internal P (w i) v)
    have hcover : core ⊆ near i ∪ broken ∪ F ∪ T := by
      intro v hv
      obtain ⟨ha, hI⟩ := (Finset.mem_filter.mp hv).2
      by_cases ht : v ∈ T
      · exact Finset.mem_union_right _ ht
      by_cases hf : v ∈ F
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hf)
      by_cases hj : J.Adj (w i) v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hI⟩)))
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hI, hj, hf, ht⟩)))
    have hcore : core.card = d := heq (w i)
    have hbroken : broken.card ≤ jc := hjc (w i)
    have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hsumF := Finset.card_union_le (near i ∪ broken) F
    have hsumJ := Finset.card_union_le (near i) broken
    omega
  have hall : ∀ s : Finset I, s.card ≤ (s.biUnion near).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have sub : near i ⊆ s.biUnion near := fun _ hx => Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
      exact (Finset.card_le_univ s).trans ((size i).trans (Finset.card_le_card sub))
  obtain ⟨b, inj, mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  have spec (i : I) : G.Adj (w i) (b i) ∧ Internal P (w i) (b i) ∧
      ¬ J.Adj (w i) (b i) ∧ b i ∉ F ∧ b i ∉ T := (Finset.mem_filter.mp (mem i)).2
  exact ⟨b, inj, fun i => (spec i).2.2.2.2, fun i =>
    ⟨hs i, (spec i).2.2.2.1, (spec i).1, (spec i).2.2.1⟩, fun i => (spec i).2.1⟩

end DenseVTSpanning
