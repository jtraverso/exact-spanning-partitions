module

public import SL_ProtectedPoolCount
public import SL_MatchedSheetConstruction

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Realize the split count by distinct intact pairs. The original matching
is retained on its complementary index set. The same exact accounting that
fixes the free orders pays the router subpool loss, including the split
pairs. The statement applies to either physical projection independently. -/
theorem split_protected_matching_indices {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (G J : SimpleGraph (V n)) (P : Partition n) (x : V n × Bool) (F D : Finset (V n))
    (e f : I ↪ V n) (N q k : ℕ) (c : ℝ)
    (he : Finset.univ.map e = physicalSheet P x false)
    (hf : Finset.univ.map f = physicalSheet P x true)
    (hmatch : ∀ i, G.Adj (e i) (f i) ∧ ¬ J.Adj (e i) (f i) ∧ ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D)) :
    let A := physicalSheet P x false
    let B := physicalSheet P x true
    let S := freePairPool e f (F ∪ D)
    let p := (A ∩ (F ∪ D)).card + (B ∩ (F ∪ D)).card
    let m := B.card
    let t := (k:ℝ)/m
    N+q+p = m → ((p+q:ℕ):ℝ)+c+1 ≤ t^2*m/100000000 →
    ∃ Q : Finset I, Q ⊆ S ∧ Q.card = q ∧
      let Z := S \ Q
      Disjoint Q Z ∧ Q ∪ Z = S ∧ Fintype.card ↥Z = N ∧
      (∀ i ∈ Q ∪ Z, GoodEdge G J F (e i) (f i) ∧ e i ∉ D ∧ f i ∉ D) ∧
      ((Finset.univ.map (restrictedPoolEmbedding e Z)) ⊆ A) ∧
      ((Finset.univ.map (restrictedPoolEmbedding f Z)) ⊆ B) ∧
      Disjoint (Finset.univ.map (restrictedPoolEmbedding e Z)) F ∧
      Disjoint (Finset.univ.map (restrictedPoolEmbedding f Z)) F ∧
      ((m-Fintype.card ↥Z:ℕ):ℝ)+c+1 ≤ t^2*m/100000000 := by
  intro A B S p m t hcount hloss
  have hcard : Fintype.card I = m := by
    have h := congrArg Finset.card hf
    simpa only [Finset.card_map,Finset.card_univ] using h
  have hprotected := freePairPool_protected_count e f (F ∪ D) (fun i => (hmatch i).2.2)
  rw [he,hf,hcard] at hprotected
  change S.card + (A ∩ (F ∪ D)).card + (B ∩ (F ∪ D)).card = m at hprotected
  have hS : S.card+p = m := by dsimp only [p]; omega
  obtain ⟨Q,hQ,hq⟩ := Finset.exists_subset_card_eq (show q ≤ S.card by omega)
  let Z := S \ Q
  have hzcard := Finset.card_sdiff_add_card_eq_card hQ
  change Z.card+Q.card = S.card at hzcard
  have hN : Fintype.card ↥Z = N := by rw [Fintype.card_coe]; omega
  have uni : Q ∪ Z = S := by
    ext i
    simp only [Z,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · exact fun hi => hi.elim (fun hu => hQ hu) And.left
    · exact fun hi => (Classical.em (i ∈ Q)).elim Or.inl (fun hiQ => Or.inr ⟨hi,hiQ⟩)
  have subset (a : I ↪ V n) : Finset.univ.map (restrictedPoolEmbedding a Z) ⊆ Finset.univ.map a := by
    rw [restrictedPool_image]
    exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have good (i : I) (hi : i ∈ S) : GoodEdge G J F (e i) (f i) ∧ e i ∉ D ∧ f i ∉ D := by
    obtain ⟨hl,hr⟩ := (freePairPool_endpoints e f _ i).mp hi
    exact ⟨⟨fun h => hl (Finset.mem_union_left _ h),fun h => hr (Finset.mem_union_left _ h),
      (hmatch i).1,(hmatch i).2.1⟩,fun h => hl (Finset.mem_union_right _ h),
      fun h => hr (Finset.mem_union_right _ h)⟩
  have free (a : I ↪ V n) (h : ∀ i ∈ S, a i ∉ F) :
      Disjoint (Finset.univ.map (restrictedPoolEmbedding a Z)) F := by
    rw [restrictedPool_image]
    apply Finset.disjoint_left.mpr
    intro u hu huF
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    exact h i (Finset.mem_sdiff.mp hi).1 huF
  refine ⟨Q,hQ,hq,Finset.disjoint_left.mpr (fun _ h hZ => (Finset.mem_sdiff.mp hZ).2 h),
    uni,hN,fun i hi => good i (uni ▸ hi),?_,?_,?_,?_,?_⟩
  · simpa only [he] using subset e
  · simpa only [hf] using subset f
  · exact free e (fun i hi => (good i hi).1.1)
  · exact free f (fun i hi => (good i hi).1.2.1)
  · have hl : m-Fintype.card ↥Z = p+q := by omega
    rwa [hl]

end
end DenseVTSpanning
