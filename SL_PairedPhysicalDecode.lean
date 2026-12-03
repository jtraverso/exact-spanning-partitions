module

public import SL_PairedRouteDecode
public import SL_PhysicalLayerSource

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section
variable {n t : ℕ} {I : Type*} [DecidableEq I]

/-- A positive transposed incidence is precisely the cross edge used after
the right endpoint of one intact pair and before the left endpoint of the
next pair. Survivor assumptions come from their two intact mate edges. -/
theorem paired_cross_good_edge (G J : SimpleGraph (V n)) (F : Finset (V n))
    (d : V n → Option (V n)) (e f : I ↪ V n) (i j : I)
    (hi : GoodEdge G J F (e i) (f i)) (hj : GoodEdge G J F (e j) (f j))
    (h : 0 < poolOrientedWeight G J d e f e f true i j) : GoodEdge G J F (f i) (e j) := by
  change 0 < poolArcWeight G J d (e j) (f i) at h
  by_cases a : survivingRectangleRelation G.Adj J.Adj d (e j) (f i)
  · exact ⟨hi.2.1,hj.1,a.1.symm,fun z => a.2.1 z.symm⟩
  · simp [poolArcWeight,a] at h

/-- A spanning order of the matched indices gives a bijection onto the
entire physical layer of size 2t. It preserves the endpoint prescription,
the consecutive surviving edges, and a supplied last-to-first closing arc. -/
theorem decode_intact_physical_layer (G J : SimpleGraph (V n)) (F : Finset (V n))
    (d : V n → Option (V n)) (e f : I ↪ V n) (W : Finset I) (ht : 0 < t)
    (route : Fin t ≃ ↥W) (hsep : Disjoint (W.map e) (W.map f))
    (hmatch : ∀ i ∈ W, GoodEdge G J F (e i) (f i))
    (hstep : ∀ i j : Fin t, i.val+1=j.val →
      0 < poolOrientedWeight G J d e f e f true (route i).val (route j).val) :
    ∃ p : Fin (2*t) ≃ ↥(W.map e ∪ W.map f),
      (∀ u v : Fin (2*t), u.val+1=v.val → GoodEdge G J F (p u).val (p v).val) ∧
      (∀ u : Fin (2*t), u.val=0 → (p u).val = e (route ⟨0,ht⟩).val) ∧
      (∀ v : Fin (2*t), v.val+1=2*t → (p v).val = f (route ⟨t-1,by omega⟩).val) ∧
      (0 < poolOrientedWeight G J d e f e f true (route ⟨t-1,by omega⟩).val (route ⟨0,ht⟩).val →
        ∀ u v : Fin (2*t), u.val+1=2*t → v.val=0 → GoodEdge G J F (p u).val (p v).val) := by
  let r : Fin t ↪ I := route.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hri (i : Fin t) : r i ∈ W := (route i).property
  have mate (i : Fin t) : GoodEdge G J F (e (r i)) (f (r i)) := hmatch _ (hri i)
  have sep (i j : Fin t) : e (r i) ≠ f (r j) := by
    intro eq
    have he : e (r i) ∈ W.map e := Finset.mem_map.mpr ⟨_,hri i,rfl⟩
    have hf : f (r j) ∈ W.map f := Finset.mem_map.mpr ⟨_,hri j,rfl⟩
    exact Finset.disjoint_left.mp hsep he (eq.symm ▸ hf)
  let w := decodedPairRoute e f r
  have hs (z : Fin (2*t)) : w z ∈ W.map e ∪ W.map f := by
    obtain ⟨i,he|hf⟩ := (decodedPairRoute_uses e f r (w z)).mp ⟨z,rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_,hri i,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_,hri i,hf⟩)
  let map (z : Fin (2*t)) : ↥(W.map e ∪ W.map f) := ⟨w z,hs z⟩
  have inj : Function.Injective map := fun _ _ h => decodedPairRoute_injective e f r sep (congrArg Subtype.val h)
  have onto : Function.Surjective map := by
    intro v
    have rep : ∃ i : Fin t, e (r i) = v.val ∨ f (r i) = v.val := by
      rcases Finset.mem_union.mp v.property with h|h
      · obtain ⟨z,hz,hv⟩ := Finset.mem_map.mp h
        refine ⟨route.symm ⟨z,hz⟩,Or.inl ?_⟩
        change e (route (route.symm ⟨z,hz⟩)).val = v.val
        rwa [route.apply_symm_apply]
      · obtain ⟨z,hz,hv⟩ := Finset.mem_map.mp h
        refine ⟨route.symm ⟨z,hz⟩,Or.inr ?_⟩
        change f (route (route.symm ⟨z,hz⟩)).val = v.val
        rwa [route.apply_symm_apply]
    obtain ⟨z,hz⟩ := (decodedPairRoute_uses e f r v.val).mpr rep
    exact ⟨z,Subtype.ext hz⟩
  let p := Equiv.ofBijective map ⟨inj,onto⟩
  refine ⟨p,decodedPairRoute_steps e f r _ mate (fun i j h =>
    paired_cross_good_edge G J F d e f _ _ (mate i) (mate j) (hstep i j h)),
    (decodedPairRoute_ends e f r ht).1,(decodedPairRoute_ends e f r ht).2,?_⟩
  intro hclose
  exact decodedPairRoute_close e f r ht _ (paired_cross_good_edge G J F d e f _ _ (mate _) (mate _) hclose)

end
end DenseVTSpanning
