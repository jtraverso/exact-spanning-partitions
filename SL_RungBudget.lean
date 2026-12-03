module

public import SL_RungCycle

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

theorem rung_boundary_distinct {V I : Type*} (a b : I → V) (body : I → List V)
    (hn : ∀ i, (rungVertices a b body i).Nodup)
    (hd : ∀ i j, i ≠ j → List.Disjoint (rungVertices a b body i) (rungVertices a b body j)) :
    ∀ i j, b i ≠ a j := by
  intro i j he
  by_cases hij : i=j
  · subst j
    have h : (a i :: (body i ++ [b i])).Nodup := hn i
    exact (List.nodup_cons.mp h).1 (by simp [← he])
  · have hbi : b i ∈ rungVertices a b body i := by simp [rungVertices]
    have haj : a j ∈ rungVertices a b body j := by simp [rungVertices]
    exact List.disjoint_left.mp (hd i j hij) hbi (he ▸ haj)

theorem rung_circuit_vertex_bound {V I : Type*} [DecidableEq V] (a b : I → V)
    (body conn : I → List V) (order : List I) (T : Finset V) (h : ℕ)
    (hinside : ∀ i, ∀ v ∈ rungVertices a b body i, v ∈ T)
    (hlen : ∀ i, (conn i).length = h) :
    (rungCircuit a b body conn order).toFinset.card ≤ T.card + order.length*h := by
  have subset : (rungCircuit a b body conn order).toFinset ⊆ T ∪ (order.flatMap conn).toFinset := by
    intro v hv
    obtain ⟨i,hi,hv'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
    rcases List.mem_append.mp hv' with h₁ | h₂
    · exact Finset.mem_union_left _ (hinside i v h₁)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨i,hi,h₂⟩))
  have lengths : (order.flatMap conn).length = order.length*h := by
    induction order with
    | nil => simp
    | cons i rest ih => simp [List.flatMap_cons,hlen,ih,Nat.succ_mul,Nat.add_comm]
  calc
    _ ≤ _ := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
    _ ≤ T.card + (order.flatMap conn).length := Nat.add_le_add_left (List.toFinset_card_le _) _
    _ = _ := by rw [lengths]

end
end DenseVTSpanning
