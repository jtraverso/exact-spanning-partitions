module

public import SL_F03Statements
public import SL_TerminalShifts

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Reinsert the reserved initial edge of every shifted visit. The paths
cover the whole original physical layer exactly once, with both original
ends in the required order. The shifted neighbor stays on its routed path. -/
theorem restore_shifted_visit_paths {I V : Type*} [DecidableEq I] [DecidableEq V]
    (A : Finset V) (shifted : Finset I) (start shiftedStart finish : I → V)
    (edge : V → V → Prop) (paths : I → List V)
    (live : ∀ j ∈ shifted, start j ∈ A)
    (distinct : Function.Injective start)
    (reserve : ∀ j ∈ shifted, edge (start j) (shiftedStart j))
    (route : ∀ j, (paths j).IsChain edge ∧ (paths j).Nodup ∧
      (paths j).head? = some (if j ∈ shifted then shiftedStart j else start j) ∧
      (paths j).getLast? = some (finish j))
    (inside : ∀ j u, u ∈ paths j → u ∈ A \ shifted.image start)
    (covers : ∀ u ∈ A \ shifted.image start, ∃! j, u ∈ paths j) :
    ∃ p : I → List V, (∀ j, (p j).IsChain edge ∧ (p j).Nodup ∧
      (p j).head? = some (start j) ∧ (p j).getLast? = some (finish j)) ∧
      (∀ j u, u ∈ p j → u ∈ A) ∧ (∀ u ∈ A, ∃! j, u ∈ p j) := by
  classical
  let p (j : I) := if j ∈ shifted then start j :: paths j else paths j
  have mem (j : I) (u : V) : u ∈ p j ↔ (j ∈ shifted ∧ u = start j) ∨ u ∈ paths j := by
    by_cases hj : j ∈ shifted <;> simp [p,hj]
  have removed (j : I) (hj : j ∈ shifted) : start j ∈ shifted.image start :=
    Finset.mem_image.mpr ⟨j,hj,rfl⟩
  refine ⟨p,?_,?_,?_⟩
  · intro j
    obtain ⟨hc,hn,hh,ht⟩ := route j
    by_cases hj : j ∈ shifted
    · rw [if_pos hj] at hh
      have keep : start j ∉ paths j :=
        fun h => (Finset.mem_sdiff.mp (inside j _ h)).2 (removed j hj)
      have ne : paths j ≠ [] := by intro he; rw [he] at hh; contradiction
      change (p j).IsChain edge ∧ _
      simp only [p,if_pos hj]
      refine ⟨List.isChain_cons.mpr ⟨?_,hc⟩,List.nodup_cons.mpr ⟨keep,hn⟩,rfl,?_⟩
      · intro u hu
        rw [hh] at hu
        exact (Option.mem_some_iff.mp hu) ▸ reserve j hj
      · rw [List.getLast?_cons_of_ne_nil ne,ht]
    · simpa only [p,if_neg hj] using And.intro hc (And.intro hn (And.intro hh ht))
  · intro j u hu
    rcases (mem j u).mp hu with ⟨hj,rfl⟩|h
    · exact live j hj
    · exact (Finset.mem_sdiff.mp (inside j u h)).1
  · intro u hu
    by_cases rem : u ∈ shifted.image start
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp rem
      refine ⟨i,(mem i u).mpr (Or.inl ⟨hi,eq.symm⟩),?_⟩
      intro j hj
      rcases (mem j u).mp hj with ⟨_,he⟩|hr
      · exact distinct (he.symm.trans eq.symm)
      · exact ((Finset.mem_sdiff.mp (inside j u hr)).2 rem).elim
    · obtain ⟨i,hi,uniq⟩ := covers u (Finset.mem_sdiff.mpr ⟨hu,rem⟩)
      refine ⟨i,(mem i u).mpr (Or.inr hi),?_⟩
      intro j hj
      rcases (mem j u).mp hj with ⟨hj,he⟩|hr
      · exact (rem (he ▸ removed j hj)).elim
      · exact uniq j hr

end
end DenseVTSpanning
