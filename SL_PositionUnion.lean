module

public import SL_PinCoarsening

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Union bound for failure of the two size and two mass tests on a single
fixed permutation stratum. -/
theorem pinnedMass_not_four_le (D : Finset V) (t : Equiv.Perm V)
    (P Q R S : Equiv.Perm V → Prop) :
    pinnedMass D t (fun p => ¬ (P p ∧ Q p ∧ R p ∧ S p)) ≤
      pinnedMass D t (fun p => ¬ P p) + pinnedMass D t (fun p => ¬ Q p) +
      pinnedMass D t (fun p => ¬ R p) + pinnedMass D t (fun p => ¬ S p) := by
  classical
  let E : Fin 4 → Equiv.Perm V → Prop :=
    ![(fun p => ¬ P p), (fun p => ¬ Q p), (fun p => ¬ R p), (fun p => ¬ S p)]
  have htest : (fun p => ¬ (P p ∧ Q p ∧ R p ∧ S p)) = (fun p => ∃ i, E i p) := by
    funext p
    apply propext
    constructor
    · intro h
      by_cases hP : P p
      · by_cases hQ : Q p
        · by_cases hR : R p
          · exact ⟨3,fun hS => h ⟨hP,hQ,hR,hS⟩⟩
          · exact ⟨2,hR⟩
        · exact ⟨1,hQ⟩
      · exact ⟨0,hP⟩
    · rintro ⟨i,hi⟩ ⟨hP,hQ,hR,hS⟩
      fin_cases i
      · exact hi hP
      · exact hi hQ
      · exact hi hR
      · exact hi hS
  rw [htest]
  refine (pinnedMass_union D t E).trans_eq ?_
  simp [Fin.sum_univ_succ,E,add_assoc]

end
end DenseVTSpanning.PermutationSampling
