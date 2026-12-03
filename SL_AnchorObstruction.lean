module

public import SL_Blowup
public import SL_OddWalk

public section
namespace DenseVTSpanning

/-- In the blow-up of an odd q-cycle, two distinct anchors in the same fibre
cannot be the ends of any odd gap shorter than q, even allowing a walk that
repeats vertices. The host itself is nonbipartite. -/
theorem x06_short_odd_gaps_impossible (q s : ℕ) (hq : 5 ≤ q) (odd : q % 2 = 1)
    (hs : 2 ≤ s) :
    ∃ (G : SimpleGraph (V (q*s))) (u v : V (q*s)),
      Host (2/(q:ℝ)) G ∧ (¬ ∃ c, Colouring G c) ∧ u ≠ v ∧
      ∀ g : ℕ, g % 2 = 1 → g < q →
        ¬ ∃ w : Fin (g+1) → V (q*s), w 0 = u ∧ w (Fin.last g) = v ∧
          ∀ i j : Fin (g+1), i.val+1 = j.val → G.Adj (w i) (w j) := by
  obtain ⟨G, fibre, u, v, host, noColours, distinct, same, adjacent⟩ :=
    existsCycleBlowup q s hq odd hs
  refine ⟨G,u,v,host,noColours,distinct,?_⟩
  rintro g hg hlt ⟨w, first, last, steps⟩
  have closed : fibre (w (Fin.last g)) = fibre (w 0) := by rw [first,last,same]
  exact (Nat.not_le_of_lt hlt) (modulus_le_odd_projected_path G.Adj fibre adjacent w steps closed hg)

end DenseVTSpanning
