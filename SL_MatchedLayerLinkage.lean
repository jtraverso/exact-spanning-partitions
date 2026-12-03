module

public import SL_SampledIndexLinkage
public import SL_PairedPathPartition

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- A surviving matched layer with sampled rectangle and degree bounds
has a spanning linkage on its actual host vertices. The distinguished
path uses exactly the remaining matched vertices. -/
theorem physical_matched_layer_spanning_linkage : ∃ H : ℝ, 0 < H ∧
    ∀ {n : ℕ} {I K : Type*} [DecidableEq I] [Fintype K] [DecidableEq K]
      (G J : SimpleGraph (V n)) (F : Finset (V n)) (d : V n → Option (V n))
      (e f : I ↪ V n) (W : Finset I) (ends : K × Bool ↪ ↥W) (r : K) (x δ : ℝ),
      let R := survivingRectangleRelation G.Adj J.Adj d
      Disjoint (W.map e) (W.map f) → (∀ i ∈ W, GoodEdge G J F (e i) (f i)) →
      0 < x → x ≤ 1 → x/2 ≤ δ → δ ≤ x → H ≤ x^6*W.card →
      TwoSidedRectangle R (W.map e) (W.map f) (narrowSampleGain x) (narrowSampleMass x) (narrowSampleWindow x) →
      (∀ i ∈ W, neighborCountRange (W.map f) (R (e i)) δ 2) →
      (∀ j ∈ W, neighborCountRange (W.map e) (fun u => R u (f j)) δ 2) →
      ((Fintype.card K-1:ℕ):ℝ) ≤ (narrowSampleGain x)^2*W.card/128 →
      ∃ paths : K → List (V n),
        (∀ j, (paths j).IsChain (GoodEdge G J F) ∧ (paths j).Nodup ∧
          (paths j).head? = some (e (ends (j,false)).val) ∧
          (paths j).getLast? = some (f (ends (j,true)).val)) ∧
        (∀ j v, v ∈ paths j → v ∈ W.map e ∪ W.map f) ∧
        (∀ v ∈ W.map e ∪ W.map f, ∃! j, v ∈ paths j) ∧
        ∀ j, j ≠ r → (paths j).length = 2*(4*hamiltonLadderIndex (narrowSampleGain x)+2) := by
  obtain ⟨H,hH,link⟩ := sampled_index_spanning_linkage
  refine ⟨H,hH,?_⟩
  intro n I K _ _ _ G J F d e f W ends r x δ R hsep hmatch hx hx1 hlo hhi hsize rect rows cols count
  classical
  let ι : ↥W ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have atIndex (u : I ↪ V n) (i : ↥W) : (ι.trans u) i = u i.val := rfl
  have mapped (u : I ↪ V n) : Finset.univ.map (ι.trans u) = W.map u := by
    rw [← Finset.map_map]
    have eq : Finset.univ.map ι = W := by ext j; simp [ι]
    rw [eq]
  obtain ⟨body,paths,cover,len⟩ := link R (ι.trans e) (ι.trans f) ends r x δ hx hx1 hlo hhi
    (by simpa only [Fintype.card_coe] using hsize) (by simpa only [mapped] using rect)
    (fun i => by simpa only [mapped,atIndex] using rows i.val i.property)
    (fun j => by simpa only [mapped,atIndex] using cols j.val j.property)
    (by simpa only [Fintype.card_coe] using count)
  have chain (j : K) : (prescribedPathVertices ends body j).IsChain
      (fun u v => 0 < poolOrientedWeight G J d e f e f true u.val v.val) := (paths j).1.imp (fun {u v} huv => by
    change 0 < poolArcWeight G J d (e v.val) (f u.val)
    change survivingRectangleRelation G.Adj J.Adj d (e v.val) (f u.val) at huv
    simp [poolArcWeight,huv])
  obtain ⟨p,hp,hmem,hpart⟩ := decode_intact_path_partition G J F d e f W hsep hmatch ends body
    (fun j => ⟨chain j,(paths j).2⟩) cover
  exact ⟨p,fun j => ⟨(hp j).1,(hp j).2.1,(hp j).2.2.1,(hp j).2.2.2.1⟩,hmem,hpart,
    fun j hj => by rw [(hp j).2.2.2.2,len j hj]⟩

end
end DenseVTSpanning
