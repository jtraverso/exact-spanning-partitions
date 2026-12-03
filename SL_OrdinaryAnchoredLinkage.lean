module

public import SL_AnchoredSampleLinkage

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Route all local pairs in an ordinary physical layer after putting back
its anchors. The output paths use each actual layer vertex once, including
every restored anchor, and avoid the specified vertex and edge faults. -/
theorem physical_ordinary_anchored_spanning_linkage : ∃ H : ℝ, 0 < H ∧
    ∀ {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K] (G J : SimpleGraph (V n))
      (F S A : Finset (V n)) (ends : K × Bool ↪ ↥A) (r : K) (x δ : ℝ),
      let R := survivingRectangleRelation G.Adj J.Adj (fun _ => none)
      S ⊆ A → Disjoint A F → 0 < x → x ≤ 1 → x/2 ≤ δ → δ ≤ x →
      H ≤ x^6*S.card → (A.card:ℝ) ≤ (1+narrowSampleGain x/8)*S.card →
      TwoSidedRectangle R S S (narrowSampleGain x) (narrowSampleMass x) (narrowSampleWindow x) →
      (∀ u ∈ A, neighborCountRange S (R u) δ 2) →
      ((Fintype.card K-1:ℕ):ℝ) ≤ (narrowSampleGain x/2)^2*A.card/128 →
      ∃ paths : K → List (V n),
        (∀ j, (paths j).IsChain (GoodEdge G J F) ∧ (paths j).Nodup ∧
          (paths j).head? = some (ends (j,false)).val ∧
          (paths j).getLast? = some (ends (j,true)).val) ∧
        (∀ j v, v ∈ paths j → v ∈ A) ∧
        (∀ v ∈ A, ∃! j, v ∈ paths j) ∧
        (∑ j, (paths j).length) = A.card ∧
        ∀ j, j ≠ r → (paths j).length = 4*hamiltonLadderIndex (narrowSampleGain x/2)+2 := by
  obtain ⟨H,hH,link⟩ := anchored_sample_spanning_linkage
  refine ⟨H,hH,?_⟩
  intro n K _ _ G J F S A ends r x δ R hsub hlive hx hx1 hlo hhi hsize hnew rect deg count
  classical
  let e : ↥A ↪ V n := ⟨Subtype.val,Subtype.val_injective⟩
  let W := Finset.univ.filter (fun v : ↥A => v.val ∈ S)
  have image : W.map e = S := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      exact Finset.mem_map.mpr ⟨⟨v,hsub hv⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  have card : W.card = S.card := by simpa only [Finset.card_map] using congrArg Finset.card image
  have rsymm (u v : V n) : R u v → R v u := by
    rintro ⟨hadj,hok,_⟩
    exact ⟨hadj.symm,fun h => hok h.symm,by simp⟩
  have eval (v : ↥A) : e v = v.val := rfl
  have backwards (v : V n) (hv : v ∈ A) : neighborCountRange S (fun u => R u v) δ 2 := by
    have same : S.filter (fun u => R u v) = S.filter (R v) := by
      ext u
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1,rsymm _ _ h.2⟩,fun h => ⟨h.1,rsymm _ _ h.2⟩⟩
    simpa only [neighborCountRange,same] using deg v hv
  obtain ⟨body,linkage,cover,len⟩ := link R e e W ends r x δ hx hx1 hlo hhi
    (by simpa only [card] using hsize) (by simpa only [Fintype.card_coe,card] using hnew)
    (by simpa only [image] using rect)
    (fun i => by simpa only [image,eval] using deg i.val i.property)
    (fun i => by simpa only [image,eval] using backwards i.val i.property)
    (by simpa only [Fintype.card_coe] using count)
  let P (j : K) := prescribedPathVertices ends body j
  let p (j : K) := (P j).map Subtype.val
  have mem (v : ↥A) (j : K) : v.val ∈ p j ↔ v ∈ P j := by
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := List.mem_map.mp h
      exact (Subtype.ext he : u=v) ▸ hu
    · intro h
      exact List.mem_map.mpr ⟨v,h,rfl⟩
  have plen (j : K) : (p j).length = (body j).length+2 := by
    simp [p,P,prescribedPathVertices,Nat.add_assoc]
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · intro j
    have chain : (p j).IsChain (GoodEdge G J F) := by
      change ((P j).map Subtype.val).IsChain (GoodEdge G J F)
      rw [List.isChain_map]
      apply (linkage j).1.imp
      intro u v h
      have he : R u.val v.val := by simpa only [eval] using rsymm (e v) (e u) h
      exact ⟨Finset.disjoint_left.mp hlive u.property,Finset.disjoint_left.mp hlive v.property,he.1,he.2.1⟩
    refine ⟨chain,(linkage j).2.map Subtype.val_injective,rfl,?_⟩
    have eq : p j = ((ends (j,false)).val :: (body j).map Subtype.val) ++ [(ends (j,true)).val] := by
      simp [p,P,prescribedPathVertices]
    rw [eq,List.getLast?_append_of_ne_nil _ (by simp)] <;> rfl
  · intro j v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property
  · intro v hv
    let z : ↥A := ⟨v,hv⟩
    obtain ⟨j,hj,unique⟩ := cover z
    exact ⟨j,(mem z j).mpr hj,fun k hk => unique k ((mem z k).mp hk)⟩
  · simpa only [plen,Fintype.card_coe] using
      (prescribed_path_order_sum ends body (fun j => (linkage j).2) cover)
  · intro j hj
    rw [plen,len j hj]

end
end DenseVTSpanning
