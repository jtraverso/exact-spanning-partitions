module

public import SL_OrbitBlocks

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {X : Type*}

/-- A transitive graph acts transitively on each connected component through
the automorphisms that preserve that component. -/
theorem connected_component_transitive (K : SimpleGraph X)
    (hTrans : ∀ x y, ∃ e : K ≃g K, e x = y) (C : K.ConnectedComponent) :
    ∀ x y : C, ∃ e : C.toSimpleGraph ≃g C.toSimpleGraph, e x = y := by
  intro x y
  obtain ⟨e, he⟩ := hTrans x.val y.val
  have hx : K.connectedComponentMk x.val = C := x.property
  have hy : K.connectedComponentMk (e x.val) = C := he ▸ y.property
  have preserved (z : X) : z ∈ C ↔ e z ∈ C := by
    change K.connectedComponentMk z = C ↔ K.connectedComponentMk (e z) = C
    constructor
    · intro hz
      have hreach : K.Reachable z x.val := SimpleGraph.ConnectedComponent.eq.mp (hz.trans hx.symm)
      exact (SimpleGraph.ConnectedComponent.eq.mpr (hreach.map e.toHom)).trans hy
    · intro hz
      have hreach : K.Reachable (e z) (e x.val) :=
        SimpleGraph.ConnectedComponent.eq.mp (hz.trans hy.symm)
      exact (SimpleGraph.ConnectedComponent.eq.mpr
        ((SimpleGraph.Iso.reachable_iff (φ := e)).mp hreach)).trans hx
  let f : C.toSimpleGraph ≃g C.toSimpleGraph :=
    { toEquiv := e.toEquiv.subtypeEquiv preserved
      map_rel_iff' := by
        intro a b
        exact e.map_rel_iff }
  exact ⟨f, Subtype.ext he⟩

theorem orbit_component_transitive_connected (H : SimpleGraph X) (U : Finset X)
    (hTrans : ∀ x y, ∃ e : H ≃g H, e x = y) (C : (orbitSeedHull H U).ConnectedComponent) :
    C.toSimpleGraph.Connected ∧
      ∀ x y : C, ∃ e : C.toSimpleGraph ≃g C.toSimpleGraph, e x = y := by
  refine ⟨C.connected_toSimpleGraph, connected_component_transitive _ ?_ C⟩
  intro x y
  obtain ⟨e, he⟩ := hTrans x y
  exact ⟨orbitSeedAut H U e, he⟩

variable [Fintype X]

def orbitHullDegree (H : SimpleGraph X) (U : Finset X) (x : X) : ℕ :=
  (Finset.univ.filter ((orbitSeedHull H U).Adj x)).card

/-- The orbit hull, even before filling in all host edges inside each component,
has a common degree bounded below by the average degree of the seed. -/
theorem orbit_hull_degree_retained (H : SimpleGraph X) (U : Finset X)
    (hTrans : ∀ x y, ∃ e : H ≃g H, e x = y) (base : X) :
    (∀ x, orbitHullDegree H U x = orbitHullDegree H U base) ∧
    (∑ x ∈ U, (U.filter (H.Adj x)).card) ≤ U.card * orbitHullDegree H U base := by
  classical
  have heq (x : X) : orbitHullDegree H U x = orbitHullDegree H U base := by
    obtain ⟨e, he⟩ := hTrans x base
    let f := orbitSeedAut H U e
    have h : orbitHullDegree H U x = orbitHullDegree H U (e x) := by
      unfold orbitHullDegree
      exact Finset.card_bij (fun y _ => e y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.map_rel_iff.mpr (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ heq => e.injective heq) (by
          intro z hz
          refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.map_rel_iff.mp ?_⟩,
            e.apply_symm_apply z⟩
          change (orbitSeedHull H U).Adj (e x) (e (e.symm z))
          simpa using (Finset.mem_filter.mp hz).2)
    simpa only [he] using h
  refine ⟨heq, ?_⟩
  calc
    _ ≤ ∑ _x ∈ U, orbitHullDegree H U base := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← heq x]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hyU, hxy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, orbitSeedHull_seed_edge H U hx hyU hxy⟩
    _ = _ := by simp

/-- All neighbours of a vertex stay in its connected component, with the same
physical count before and after passage to the component's subtype. -/
theorem orbit_component_degree_eq (H : SimpleGraph X) (U : Finset X)
    (C : (orbitSeedHull H U).ConnectedComponent) [Fintype C] (x : C) :
    (Finset.univ.filter (C.toSimpleGraph.Adj x)).card = orbitHullDegree H U x.val := by
  classical
  let K := orbitSeedHull H U
  unfold orbitHullDegree
  refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro y _ z _ h
    exact Subtype.ext h
  · intro z hz
    have hxz : K.Adj x.val z := (Finset.mem_filter.mp hz).2
    have hmem : K.connectedComponentMk z = C :=
      (SimpleGraph.ConnectedComponent.eq.mpr hxz.reachable).symm.trans x.property
    exact ⟨⟨z,hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩, rfl⟩

end
end DenseVTSpanning
