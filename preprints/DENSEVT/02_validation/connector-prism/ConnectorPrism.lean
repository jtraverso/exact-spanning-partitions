import Mathlib

/-! The Cartesian product of a clique and a single edge, with its vertical matching.
    This independent worked example is separate from the fifteen frozen manuscript statements. -/

namespace ConnectorPrism

open scoped Classical
noncomputable section

abbrev Vertex (m : ℕ) := Fin m × Bool

/-- Each layer is a clique, and opposite copies of each vertex are joined. -/
def prism (m : ℕ) : SimpleGraph (Vertex m) where
  Adj u v := (u.2 = v.2 ∧ u.1 ≠ v.1) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h.symm, Ne.symm h'⟩
    · exact Or.inr ⟨h.symm, Ne.symm h'⟩⟩
  loopless := ⟨by intro u h; rcases h with h | h <;> exact h.2 rfl⟩

/-- The graph on the same vertex set consisting of the vertical matching. -/
def matching (m : ℕ) : SimpleGraph (Vertex m) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨by intro u v h; exact ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨by intro u h; exact h.2 rfl⟩

private theorem opposite {b c : Bool} (h : b ≠ c) : c = !b := by
  cases b <;> cases c <;> simp_all

private theorem different (b : Bool) : b ≠ !b := by cases b <;> decide

theorem matching_le (m : ℕ) : matching m ≤ prism m := fun _ _ h => Or.inr h

theorem matching_degree {m : ℕ} (x : Vertex m) : (matching m).degree x = 1 := by
  classical
  let y : Vertex m := (x.1, !x.2)
  have hy : (matching m).Adj x y := ⟨rfl, different _⟩
  have one : (matching m).neighborFinset x = {y} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro h
      exact Prod.ext h.1.symm (opposite h.2)
    · rintro rfl
      exact hy
  change ((matching m).neighborFinset x).card = 1
  simp [one]

theorem prism_degree {m : ℕ} (x : Vertex m) : (prism m).degree x = m := by
  classical
  let neighbor (i : Fin m) : Vertex m := (i, if i = x.1 then !x.2 else x.2)
  have adjacent (i : Fin m) : (prism m).Adj x (neighbor i) := by
    by_cases h : i = x.1
    · exact Or.inr ⟨h.symm, by simpa [neighbor, h] using different x.2⟩
    · exact Or.inl ⟨by simp [neighbor, h], Ne.symm h⟩
  let f : Fin m → (prism m).neighborSet x := fun i => ⟨neighbor i, adjacent i⟩
  have injective : Function.Injective f := by
    intro i j h
    exact congrArg (fun u : (prism m).neighborSet x => u.val.1) h
  have surjective : Function.Surjective f := by
    intro z
    refine ⟨z.val.1, Subtype.ext (Prod.ext rfl ?_)⟩
    change (if z.val.1 = x.1 then !x.2 else x.2) = z.val.2
    rcases z.property with h | h
    · rw [if_neg (Ne.symm h.2)]
      exact h.1
    · rw [if_pos h.1.symm]
      exact (opposite h.2).symm
  calc
    (prism m).degree x = Fintype.card ((prism m).neighborSet x) :=
      ((prism m).card_neighborSet_eq_degree x).symm
    _ = Fintype.card (Fin m) := (Fintype.card_congr (Equiv.ofBijective f ⟨injective, surjective⟩)).symm
    _ = m := Fintype.card_fin m

theorem prism_vertex_transitive {m : ℕ} (x y : Vertex m) :
    ∃ a : prism m ≃g prism m, a x = y := by
  let s := Equiv.swap x.1 y.1
  let t := Equiv.swap x.2 y.2
  let a : prism m ≃g prism m := {
    toEquiv := s.prodCongr t
    map_rel_iff' := by
      intro u v
      change (t u.2 = t v.2 ∧ s u.1 ≠ s v.1 ∨ s u.1 = s v.1 ∧ t u.2 ≠ t v.2) ↔
        (u.2 = v.2 ∧ u.1 ≠ v.1 ∨ u.1 = v.1 ∧ u.2 ≠ v.2)
      simp only [ne_eq, Equiv.apply_eq_iff_eq] }
  exact ⟨a, Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _)⟩

theorem prism_connected {m : ℕ} (hm : 0 < m) : (prism m).Connected := by
  let i : Fin m := ⟨0,hm⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := prism m)).2
  refine ⟨(i, false), ?_⟩
  rintro ⟨j,b⟩
  have inLayer : (prism m).Reachable (i, false) (j, false) := by
    by_cases h : i = j
    · rw [h]
    · exact (show (prism m).Adj (i, false) (j, false) from Or.inl ⟨rfl, h⟩).reachable
  cases b with
  | false => exact inLayer
  | true => exact inLayer.trans (show (prism m).Adj (j,false) (j,true) from Or.inr ⟨rfl, (by decide : false ≠ true)⟩).reachable

/-- The surviving edges are exactly the edges of the two disjoint cliques. -/
theorem surviving_adj {m : ℕ} (u v : Vertex m) :
    (prism m \ matching m).Adj u v ↔ u.2 = v.2 ∧ u.1 ≠ v.1 := by
  rw [SimpleGraph.sdiff_adj]
  change ((u.2 = v.2 ∧ u.1 ≠ v.1 ∨ u.1 = v.1 ∧ u.2 ≠ v.2) ∧
    ¬(u.1 = v.1 ∧ u.2 ≠ v.2)) ↔ u.2 = v.2 ∧ u.1 ≠ v.1
  tauto

private theorem walk_same_layer {m : ℕ} {u v : Vertex m}
    (p : (prism m \ matching m).Walk u v) : u.2 = v.2 := by
  induction p with
  | nil => rfl
  | cons edge tail ih => exact ((surviving_adj _ _).mp edge).1.trans ih

theorem removal_disconnects {m : ℕ} (hm : 0 < m) : ¬(prism m \ matching m).Connected := by
  intro connected
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨w⟩ := connected (i, false) (i, true)
  have impossible : false = true := walk_same_layer w
  cases impossible

theorem clique_prism_example {m : ℕ} (hm : 3 ≤ m) :
    Fintype.card (Vertex m) = 2*m ∧ (prism m).Connected ∧
    (∀ x y : Vertex m, ∃ a : prism m ≃g prism m, a x = y) ∧
    (∀ x : Vertex m, (prism m).degree x = m) ∧ matching m ≤ prism m ∧
    (∀ x : Vertex m, (matching m).degree x = 1) ∧ ¬(prism m \ matching m).Connected :=
  ⟨by simp [Vertex, Nat.mul_comm], prism_connected (by omega), prism_vertex_transitive,
    prism_degree, matching_le m, matching_degree, removal_disconnects (by omega)⟩

end
end ConnectorPrism

#print axioms ConnectorPrism.surviving_adj
#print axioms ConnectorPrism.clique_prism_example
