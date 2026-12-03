module

public import SL_PairedPhysicalDecode

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Interleave the two physical vertices of every matched index, separately
on each member of a spanning path partition. The paths retain their exact
endpoints, double their orders, and partition the full physical layer. -/
theorem decode_intact_path_partition {n : ℕ} {I H : Type*} [DecidableEq I]
    (G J : SimpleGraph (V n)) (F : Finset (V n)) (d : V n → Option (V n))
    (e f : I ↪ V n) (W : Finset I)
    (hsep : Disjoint (W.map e) (W.map f)) (hmatch : ∀ i ∈ W, GoodEdge G J F (e i) (f i))
    (ends : H × Bool ↪ ↥W) (body : H → List ↥W)
    (hpaths : ∀ j, (ends (j,false) :: (body j ++ [ends (j,true)])).IsChain
      (fun i k => 0 < poolOrientedWeight G J d e f e f true i.val k.val) ∧
      (ends (j,false) :: (body j ++ [ends (j,true)])).Nodup)
    (hpartition : ∀ i, ∃! j, i ∈ ends (j,false) :: (body j ++ [ends (j,true)])) :
    ∃ paths : H → List (V n),
      (∀ j, (paths j).IsChain (GoodEdge G J F) ∧ (paths j).Nodup ∧
        (paths j).head? = some (e (ends (j,false)).val) ∧
        (paths j).getLast? = some (f (ends (j,true)).val) ∧
        (paths j).length = 2*((body j).length+2)) ∧
      (∀ j v, v ∈ paths j → v ∈ W.map e ∪ W.map f) ∧
      (∀ v ∈ W.map e ∪ W.map f, ∃! j, v ∈ paths j) := by
  classical
  let C (j : H) := ends (j,false) :: (body j ++ [ends (j,true)])
  let P (xs : List ↥W) := xs.flatMap (fun i => [e i.val,f i.val])
  have sep (i j : ↥W) : e i.val ≠ f j.val := by
    intro he
    have hL : e i.val ∈ W.map e := Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩
    have hR : f j.val ∈ W.map f := Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩
    exact Finset.disjoint_left.mp hsep hL (he.symm ▸ hR)
  have chain (xs : List ↥W) (hc : xs.IsChain
      (fun i k => 0 < poolOrientedWeight G J d e f e f true i.val k.val)) :
      (P xs).IsChain (GoodEdge G J F) := by
    induction xs with
    | nil => simp [P]
    | cons i xs ih =>
      apply List.isChain_cons_cons.mpr
      refine ⟨hmatch i.val i.property,?_⟩
      cases xs with
      | nil => exact List.isChain_singleton _
      | cons j xs =>
        have hh := List.isChain_cons_cons.mp hc
        exact List.isChain_cons_cons.mpr ⟨paired_cross_good_edge G J F d e f i.val j.val
          (hmatch _ i.property) (hmatch _ j.property) hh.1,ih hh.2⟩
  have nodup (xs : List ↥W) (hn : xs.Nodup) : (P xs).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      simp [sep i i]
    · apply hn.imp
      intro i j hij
      apply List.disjoint_left.mpr
      intro v hv hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv hw
      rcases hv with rfl|rfl <;> rcases hw with he|he
      · exact hij (Subtype.ext (e.injective he))
      · exact sep i j he
      · exact sep j i he.symm
      · exact hij (Subtype.ext (f.injective he))
  have len (xs : List ↥W) : (P xs).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change ((P xs).length+1)+1 = 2*(xs.length+1)
      omega
  have mem (xs : List ↥W) (v : V n) : v ∈ P xs ↔ ∃ i ∈ xs, v=e i.val ∨ v=f i.val := by
    simp only [P,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨fun j => P (C j),?_,?_,?_⟩
  · intro j
    refine ⟨chain _ (hpaths j).1,nodup _ (hpaths j).2,rfl,?_,?_⟩
    · have he : P (C j) = ([e (ends (j,false)).val,f (ends (j,false)).val] ++ P (body j)) ++
          [e (ends (j,true)).val,f (ends (j,true)).val] := by
        simp [P,C,List.flatMap_append,List.append_assoc]
      change (P (C j)).getLast? = some (f (ends (j,true)).val)
      rw [he,List.getLast?_append_of_ne_nil _ (by simp)] <;> rfl
    · rw [len]
      simp [C,Nat.add_assoc]
  · intro j v hv
    obtain ⟨i,_,he|he⟩ := (mem _ _).mp hv
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i.val,i.property,he.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i.val,i.property,he.symm⟩)
  · intro v hv
    have hp : ∃ i : ↥W, v=e i.val ∨ v=f i.val := by
      rcases Finset.mem_union.mp hv with hv|hv
      · obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hv
        exact ⟨⟨i,hi⟩,Or.inl he.symm⟩
      · obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hv
        exact ⟨⟨i,hi⟩,Or.inr he.symm⟩
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj,hu⟩ := hpartition i
    refine ⟨j,(mem _ _).mpr ⟨i,hj,hi⟩,?_⟩
    intro k hk
    obtain ⟨z,hz,hv'⟩ := (mem _ _).mp hk
    have he : z=i := by
      rcases hv' with hz|hz <;> rcases hi with hi|hi
      · exact Subtype.ext (e.injective (hz.symm.trans hi))
      · exact (sep z i (hz.symm.trans hi)).elim
      · exact (sep i z (hi.symm.trans hz)).elim
      · exact Subtype.ext (f.injective (hz.symm.trans hi))
    exact hu k (he ▸ hz)

end
end DenseVTSpanning
