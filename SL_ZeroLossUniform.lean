module

public import SL_PairedHostRouting
public import SL_MatchingCharges

@[expose] public section

namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Uniform zero-loss matching extension in connected vertex-transitive hosts.
The fault budget is cubic in density and the order thresholds are sixth-power. -/
theorem zero_loss_matching_uniform :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1/2 →
    ∃ L N : ℕ, 3 ≤ L ∧ (L : ℝ)*α^6 ≤ C ∧ (N : ℝ)*α^6 ≤ C ∧
    ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host α G →
    ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α c G P ∧
    ∀ (F : Finset (V n)) (J M : SimpleGraph (V n)),
      (∀ x y, M.Adj x y → GoodEdge G J F x y) →
      (∀ x y z, M.Adj x y → M.Adj x z → y = z) →
      Budget (c*α^3) P G F J (2*(EdgePairs M).card) →
      L ≤ n - (F.card + 2*(EdgePairs M).card) →
      (n - F.card) % 2 = 0 →
      (∀ s, Colouring G s → Imbalance F s = 0) →
      ∃ Q : SimpleGraph (V n), M ≤ Q ∧
        (∀ x y, Q.Adj x y → GoodEdge G J F x y) ∧
        (∀ x, x ∉ F → ∃! y, Q.Adj x y) := by
  obtain ⟨C, c, hC, hc, H⟩ := e18Upper_proof
  refine ⟨C, c, hC, hc, ?_⟩
  intro α ha hα
  obtain ⟨L, N, hL, Lbound, Nbound, hosts⟩ := H α ha hα
  refine ⟨L, N, hL, Lbound, Nbound, ?_⟩
  intro n G hn host
  obtain ⟨P, admissible, cuts, route, _⟩ := hosts n G hn host
  refine ⟨P, admissible, cuts, ?_⟩
  intro F J M edges uniqueM budget room evenQ balanced
  classical
  have cardM := matching_fault_card edges uniqueM
  have size : (F ∪ matchedVertices M).card ≤ n := by
    simpa using Finset.card_le_univ (F ∪ matchedVertices M)
  apply zero_loss_matching_of_routesAt route edges uniqueM
  · simpa only [Budget, cardM, Nat.add_zero] using budget
  · simpa only [cardM] using room
  · omega
  · intro s hs
    rw [matching_fault_imbalance edges uniqueM s hs]
    exact balanced s hs

end
end DenseVTSpanning
