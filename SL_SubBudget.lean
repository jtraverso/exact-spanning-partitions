module

public import SL_F03Statements

public section

namespace DenseVTSpanning

open scoped BigOperators

/-- Marking roots as deleted vertices uses at most the charge that was already
credited for the root graph in the subdivision budget. -/
theorem budget_after_marking_roots {n h : ℕ} {G J : SimpleGraph (V n)}
    {F : Finset (V n)} {P : Partition n} {ε ε' : ℝ}
    (root : V h → V n) (hε : ε' ≤ ε) (hb : Budget ε' P G F J h) :
    Budget ε P G (F ∪ Finset.univ.image root) J 0 := by
  classical
  obtain ⟨hj, jc, hlocal, hcharge⟩ := hb
  refine ⟨hj, jc, hlocal, ?_⟩
  have hi : (Finset.univ.image root).card ≤ h := by
    simpa using (Finset.card_image_le (f := root) (s := Finset.univ))
  have hu : (F ∪ Finset.univ.image root).card ≤ F.card + h :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left hi _)
  let jq := ((EdgePairs J).filter (fun e => ¬ Internal P e.1 e.2)).card
  change ((F.card + h + jc + jq : ℕ) : ℝ) ≤ ε' * n at hcharge
  change ((((F ∪ Finset.univ.image root).card + 0 + jc + jq) : ℕ) : ℝ) ≤ ε * n
  calc
    _ ≤ ((F.card + h + jc + jq : ℕ) : ℝ) := by exact_mod_cast (by omega :
      (F ∪ Finset.univ.image root).card + 0 + jc + jq ≤ F.card + h + jc + jq)
    _ ≤ ε' * n := hcharge
    _ ≤ ε * n := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)

/-- Each target edge pays for at least L different interior vertices in the
spanning-order identity. -/
theorem subdivision_edge_count_budget {n h L : ℕ} {G : SimpleGraph (V n)}
    {H : SimpleGraph (V h)} {F : Finset (V n)} {root : V h → V n}
    {len : V h × V h → ℕ} (hc : SubCompatible L G H F root len) :
    (EdgePairs H).card * L ≤ n := by
  classical
  obtain ⟨_, _, _, hlen, htotal, _⟩ := hc
  have hs : (∑ _e ∈ EdgePairs H, L) ≤ ∑ e ∈ EdgePairs H, (len e - 1) := by
    apply Finset.sum_le_sum
    intro e he
    have he' := hlen e he
    omega
  have hk : (EdgePairs H).card * L ≤ ∑ e ∈ EdgePairs H, (len e - 1) := by
    simpa using hs
  omega

/-- Half the density suffices to choose all auxiliary incidences once the
minimum interior order is at least four divided by the density. -/
theorem subdivision_incidence_room {n h L : ℕ} {α ε' : ℝ}
    {G : SimpleGraph (V n)} {H : SimpleGraph (V h)} {F : Finset (V n)}
    {root : V h → V n} {len : V h × V h → ℕ}
    (hα : 0 < α) (hε : ε' ≤ α/2) (hscale : 4 ≤ α * (L : ℝ))
    (hc : SubCompatible L G H F root len) :
    ε' * (n : ℝ) + 2 * ((EdgePairs H).card : ℝ) ≤ α * (n : ℝ) := by
  have hk : ((EdgePairs H).card : ℝ) * L ≤ n := by
    exact_mod_cast subdivision_edge_count_budget hc
  have h₁ := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (EdgePairs H).card : (0:ℝ) ≤ _)
  have h₂ := mul_le_mul_of_nonneg_left hk hα.le
  have h₃ := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n : (0:ℝ) ≤ _)
  nlinarith only [h₁, h₂, h₃]

theorem compatible_lower_order {n k L L' : ℕ} {G : SimpleGraph (V n)} {F : Finset (V n)}
    {R : Request n k} (h : L ≤ L') (hc : Compatible G F L' R) : Compatible G F L R := by
  obtain ⟨hk, hl, hsum, hnodup, hav, hcol⟩ := hc
  exact ⟨hk, fun i => h.trans (hl i), hsum, hnodup, hav, hcol⟩

end DenseVTSpanning
