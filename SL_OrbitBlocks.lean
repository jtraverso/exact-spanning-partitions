module

public import SL_F03Statements

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {X : Type*}

/-- The spanning graph whose edges are all automorphic translates of edges of H[U]. -/
def orbitSeedHull (H : SimpleGraph X) (U : Finset X) : SimpleGraph X where
  Adj x y := H.Adj x y ∧ ∃ e : H ≃g H, e x ∈ U ∧ e y ∈ U
  symm := ⟨fun x y h => by
    obtain ⟨hxy, e, hx, hy⟩ := h
    exact ⟨hxy.symm, e, hy, hx⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩

theorem orbitSeedHull_le (H : SimpleGraph X) (U : Finset X) : orbitSeedHull H U ≤ H :=
  fun _ _ h => h.1

theorem orbitSeedHull_seed_edge (H : SimpleGraph X) (U : Finset X) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : H.Adj x y) : (orbitSeedHull H U).Adj x y :=
  ⟨hxy, RelIso.refl _, hx, hy⟩

private theorem hull_aut_forward (H : SimpleGraph X) (U : Finset X) (e : H ≃g H)
    {x y : X} (h : (orbitSeedHull H U).Adj x y) : (orbitSeedHull H U).Adj (e x) (e y) := by
  obtain ⟨hxy, f, hx, hy⟩ := h
  refine ⟨e.map_rel_iff.mpr hxy, e.symm.trans f, ?_, ?_⟩
  · change f (e.symm (e x)) ∈ U
    simpa using hx
  · change f (e.symm (e y)) ∈ U
    simpa using hy

/-- Every automorphism of the original host acts on the sparse orbit hull. -/
def orbitSeedAut (H : SimpleGraph X) (U : Finset X) (e : H ≃g H) :
    orbitSeedHull H U ≃g orbitSeedHull H U where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      simpa using hull_aut_forward H U e.symm h
    · exact hull_aut_forward H U e

variable [Fintype X]

/-- Finite numeric labels distinguish precisely the connected components of the hull. -/
def orbitSeedLabel (H : SimpleGraph X) (U : Finset X) (x : X) : ℕ := by
  let K := orbitSeedHull H U
  letI : Fintype K.ConnectedComponent := Fintype.ofFinite _
  exact (Fintype.equivFin K.ConnectedComponent (K.connectedComponentMk x)).val

theorem orbitSeedLabel_eq_iff (H : SimpleGraph X) (U : Finset X) (x y : X) :
    orbitSeedLabel H U x = orbitSeedLabel H U y ↔ (orbitSeedHull H U).Reachable x y := by
  let K := orbitSeedHull H U
  letI : Fintype K.ConnectedComponent := Fintype.ofFinite _
  let e := Fintype.equivFin K.ConnectedComponent
  change (e (K.connectedComponentMk x)).val = (e (K.connectedComponentMk y)).val ↔ _
  exact (Fin.val_injective.eq_iff.trans e.injective.eq_iff).trans SimpleGraph.ConnectedComponent.eq

theorem orbitSeedLabel_aut (H : SimpleGraph X) (U : Finset X) (e : H ≃g H) (x y : X) :
    orbitSeedLabel H U (e x) = orbitSeedLabel H U (e y) ↔
      orbitSeedLabel H U x = orbitSeedLabel H U y := by
  rw [orbitSeedLabel_eq_iff, orbitSeedLabel_eq_iff]
  exact SimpleGraph.Iso.reachable_iff (φ := orbitSeedAut H U e)

def orbitSeedDegree (H : SimpleGraph X) (U : Finset X) (x : X) : ℕ :=
  (Finset.univ.filter (fun y => orbitSeedLabel H U x = orbitSeedLabel H U y ∧ H.Adj x y)).card

theorem orbitSeed_degree_aut (H : SimpleGraph X) (U : Finset X) (e : H ≃g H) (x : X) :
    orbitSeedDegree H U x = orbitSeedDegree H U (e x) := by
  classical
  unfold orbitSeedDegree
  refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hclass, hadj⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (orbitSeedLabel_aut H U e x y).mpr hclass, e.map_rel_iff.mpr hadj⟩
  · intro y _ z _ heq
    exact e.injective heq
  · intro z hz
    obtain ⟨hclass, hadj⟩ := (Finset.mem_filter.mp hz).2
    refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply z⟩
    · apply (orbitSeedLabel_aut H U e x _).mp
      simpa using hclass
    · apply e.map_rel_iff.mp
      simpa using hadj

/-- The induced component degree is constant. On every seed vertex the component
contains all seed neighbours. Hence its common degree is at least the seed average. -/
theorem orbitSeed_regular (H : SimpleGraph X) (U : Finset X)
    (hTrans : ∀ x y, ∃ e : H ≃g H, e x = y) (base : X) :
    (∀ x, orbitSeedDegree H U x = orbitSeedDegree H U base) ∧
    (∑ x ∈ U, (U.filter (H.Adj x)).card) ≤ U.card * orbitSeedDegree H U base ∧
    orbitSeedDegree H U base ≤ (Finset.univ.filter (H.Adj base)).card := by
  classical
  have heq (x : X) : orbitSeedDegree H U x = orbitSeedDegree H U base := by
    obtain ⟨e, he⟩ := hTrans x base
    simpa only [he] using orbitSeed_degree_aut H U e x
  refine ⟨heq, ?_, ?_⟩
  · calc
      _ ≤ ∑ _x ∈ U, orbitSeedDegree H U base := by
        apply Finset.sum_le_sum
        intro x hx
        rw [← heq x]
        apply Finset.card_le_card
        intro y hy
        obtain ⟨hyU, hxy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (orbitSeedLabel_eq_iff H U x y).mpr (orbitSeedHull_seed_edge H U hx hyU hxy).reachable, hxy⟩
      _ = _ := by simp
  · apply Finset.card_le_card
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2⟩

end
end DenseVTSpanning
