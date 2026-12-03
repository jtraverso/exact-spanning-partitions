module

public import SL_PhysicalConnector

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

variable {n : ℕ}

def coarseConnectorGraph (G : SimpleGraph (V n)) (P : Partition n) : SimpleGraph (Fin P.r) where
  Adj a b := a ≠ b ∧ ∃ x y, P.block x = a ∧ P.block y = b ∧ G.Adj x y
  symm := ⟨fun _ _ h => by
    obtain ⟨hn,u,v,hu,hv,he⟩ := h
    exact ⟨hn.symm,v,u,hv,hu,he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A host walk projects to a quotient walk after the steps that stay in
the same coarse block are contracted. -/
theorem coarse_connector_connected {G : SimpleGraph (V n)} {P : Partition n} {α : ℝ}
    (hG : Host α G) (hP : Admissible α G P) : (coarseConnectorGraph G P).Connected := by
  let K := coarseConnectorGraph G P
  have step {u v : V n} (he : G.Adj u v) : K.Reachable (P.block u) (P.block v) := by
    by_cases hb : P.block u = P.block v
    · rw [hb]
    · exact (show K.Adj (P.block u) (P.block v) from ⟨hb,u,v,rfl,rfl,he⟩).reachable
  have project {u v : V n} (w : G.Walk u v) : K.Reachable (P.block u) (P.block v) := by
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons he _ ih => exact (step he).trans ih
  letI : Nonempty (Fin P.r) := ⟨⟨0,hP.1⟩⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨u,rfl⟩ := hP.2.2.1 a
  obtain ⟨v,rfl⟩ := hP.2.2.1 b
  obtain ⟨w⟩ := hG.1.preconnected u v
  exact project w

/-- Select a coarse spanning tree and one available physical connector
type for every one of its unordered edges, including the empty tree when
there is only a single block. -/
theorem coarse_spanning_tree_types {G : SimpleGraph (V n)} {P : Partition n} {α : ℝ}
    (hG : Host α G) (hP : Admissible α G P) :
    ∃ T : SimpleGraph (Fin P.r), T ≤ coarseConnectorGraph G P ∧ T.IsTree ∧
      ∃ x y : EdgeIndex T → V n, ∀ e, P.block (x e) = e.val.1 ∧ P.block (y e) = e.val.2 ∧
        G.Adj (x e) (y e) ∧ ¬ Internal P (x e) (y e) := by
  obtain ⟨T,hT,htree⟩ := (coarse_connector_connected hG hP).exists_isTree_le
  have hex (e : EdgeIndex T) : ∃ x y, P.block x = e.val.1 ∧ P.block y = e.val.2 ∧
      G.Adj x y ∧ ¬ Internal P x y := by
    have he : T.Adj e.val.1 e.val.2 := (Finset.mem_filter.mp e.property).2.2
    obtain ⟨hne,x,y,hx,hy,hxy⟩ := hT he
    exact ⟨x,y,hx,hy,hxy,fun q => hne (hx.symm.trans (q.1.trans hy))⟩
  choose x y hxy using hex
  exact ⟨T,hT,htree,x,y,hxy⟩

end
end DenseVTSpanning
