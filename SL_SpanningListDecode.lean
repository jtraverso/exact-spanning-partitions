module

public import SL_PairedPhysicalDecode

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- A simple spanning list enumerates its entire finite vertex type
in its given order. -/
theorem spanning_list_enumeration {U : Type*} [Fintype U]
    (C : List U) (hn : C.Nodup) (hspan : ∀ v, v ∈ C) :
    C.length = Fintype.card U ∧
      ∃ route : Fin (Fintype.card U) ≃ U, List.ofFn (fun i => route i) = C := by
  let e := Equiv.ofBijective C.get ⟨hn.injective_get,fun v => List.mem_iff_get.mp (hspan v)⟩
  have hlen : C.length = Fintype.card U := by simpa using Fintype.card_congr e
  refine ⟨hlen,?_⟩
  generalize ht : Fintype.card U = t
  obtain rfl : C.length = t := hlen.trans ht
  exact ⟨e,List.ofFn_get C⟩

/-- Decode a simple spanning path of intact matched indices, preserving its
prescribed first and last vertices. A closing arc in the index list gives
the closing edge of the same physical traversal. -/
theorem decode_spanning_intact_list {n : ℕ} {I : Type*} [DecidableEq I]
    (G J : SimpleGraph (V n)) (F : Finset (V n)) (d : V n → Option (V n))
    (e f : I ↪ V n) (W : Finset I) (C : List ↥W) (x y : ↥W)
    (hsep : Disjoint (W.map e) (W.map f)) (hmatch : ∀ i ∈ W, GoodEdge G J F (e i) (f i))
    (hh : C.head? = some x) (hl : C.getLast? = some y)
    (hn : C.Nodup) (hspan : ∀ z, z ∈ C)
    (hc : C.IsChain (fun i j => 0 < poolOrientedWeight G J d e f e f true i.val j.val)) :
    ∃ p : Fin (2*W.card) ≃ ↥(W.map e ∪ W.map f),
      (∀ u v : Fin (2*W.card), u.val+1=v.val → GoodEdge G J F (p u).val (p v).val) ∧
      (∀ u : Fin (2*W.card), u.val=0 → (p u).val = e x.val) ∧
      (∀ v : Fin (2*W.card), v.val+1=2*W.card → (p v).val = f y.val) ∧
      ((C ++ [x]).IsChain (fun i j => 0 < poolOrientedWeight G J d e f e f true i.val j.val) →
        ∀ u v : Fin (2*W.card), u.val+1=2*W.card → v.val=0 → GoodEdge G J F (p u).val (p v).val) := by
  classical
  have ht : 0 < W.card := Finset.card_pos.mpr ⟨x.val,x.property⟩
  have he : ∃ route : Fin W.card ≃ ↥W, List.ofFn (fun i => route i) = C := by
    let Q (t : ℕ) := ∃ route : Fin t ≃ ↥W, List.ofFn (fun i => route i) = C
    have hQ : Q (Fintype.card ↥W) := (spanning_list_enumeration C hn hspan).2
    exact Eq.mp (congrArg Q (Fintype.card_coe W)) hQ
  obtain ⟨route,hr⟩ := he
  have hn' : List.ofFn (fun i => route i) ≠ [] := fun he =>
    (Nat.ne_of_gt ht) (List.ofFn_eq_nil_iff.mp he)
  have hx : route ⟨0,ht⟩ = x := by
    rw [←hr,List.head?_eq_some_head hn',List.head_ofFn] at hh
    exact Option.some.inj hh
  have hy : route ⟨W.card-1,by omega⟩ = y := by
    rw [←hr,List.getLast?_eq_some_getLast hn',List.getLast_ofFn] at hl
    exact Option.some.inj hl
  let D := fun i j : ↥W => 0 < poolOrientedWeight G J d e f e f true i.val j.val
  have hidx : (List.ofFn (fun i => route i)).IsChain D := hr.symm ▸ hc
  have hstep (i j : Fin W.card) (hij : i.val+1=j.val) : D (route i) (route j) := by
    have hj : i.val+1 < W.card := by omega
    have he : (⟨i.val+1,hj⟩ : Fin W.card) = j := Fin.ext hij
    exact he ▸ (List.isChain_ofFn.mp hidx i.val hj)
  obtain ⟨p,hs,hfirst,hlast,hclose⟩ := decode_intact_physical_layer G J F d e f W ht
    route hsep hmatch hstep
  refine ⟨p,hs,?_,?_,?_⟩
  · intro u hu
    simpa only [hx] using hfirst u hu
  · intro v hv
    simpa only [hy] using hlast v hv
  · intro h
    have closing : D y x := (List.isChain_append.mp h).2.2 y (by simp [hl]) x (by simp)
    apply hclose
    simpa only [hx,hy] using closing

/-- A Hamilton cycle on the intact indices decodes directly into a closed
simple spanning order on the two disjoint physical sheets. -/
theorem decode_spanning_intact_cycle {n : ℕ} {I : Type*} [DecidableEq I]
    (G J : SimpleGraph (V n)) (F : Finset (V n)) (d : V n → Option (V n))
    (e f : I ↪ V n) (W : Finset I)
    (hsep : Disjoint (W.map e) (W.map f)) (hmatch : ∀ i ∈ W, GoodEdge G J F (e i) (f i))
    (hcycle : ∃ (x : ↥W) (C : List ↥W), C.head? = some x ∧ C.Nodup ∧
      (C ++ [x]).IsChain (fun i j => 0 < poolOrientedWeight G J d e f e f true i.val j.val) ∧
      ∀ z, z ∈ C) :
    ∃ p : Fin (2*W.card) ≃ ↥(W.map e ∪ W.map f),
      (∀ u v : Fin (2*W.card), u.val+1=v.val → GoodEdge G J F (p u).val (p v).val) ∧
      (∀ u v : Fin (2*W.card), u.val+1=2*W.card → v.val=0 → GoodEdge G J F (p u).val (p v).val) := by
  obtain ⟨x,C,hh,hn,hc,hspan⟩ := hcycle
  have hne : C ≠ [] := by rintro rfl; simp at hh
  obtain ⟨p,hs,_,_,hclose⟩ := decode_spanning_intact_list G J F d e f W C x (C.getLast hne)
    hsep hmatch hh (List.getLast?_eq_some_getLast hne) hn hspan (List.isChain_append.mp hc).1
  exact ⟨p,hs,hclose hc⟩

end
end DenseVTSpanning
