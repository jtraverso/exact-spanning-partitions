module

public import SL_SubBudget
public import SL_Select
public import SL_Splice

public section

namespace DenseVTSpanning

/-- The reduction takes place on the original routing partition, including
after deleting every root and reserving both incidence edges of every path. -/
theorem subdivisionsAt_of_routesAt {n L L' : ℕ} {G : SimpleGraph (V n)}
    {P : Partition n} {α ε ε' : ℝ}
    (hh : Host α G) (hα : 0 < α) (hε : ε' ≤ ε) (hdensity : ε' ≤ α/2)
    (hL : 3 ≤ L') (hLL : L ≤ L') (hscale : 4 ≤ α * (L' : ℝ))
    (hroutes : RoutesAt ε L G P) : SubdivisionsAt ε' L' G P := by
  classical
  intro F J h H root len hb hc
  have room := subdivision_incidence_room hα hdensity hscale hc
  obtain ⟨left, right, hinj, hav, hleft, hright⟩ :=
    selectSubdivisionNeighbors hh hb hc.2.2.1 room
  have hreq := interiorRequest_compatible G H F root len left right hL hc hinj
    (fun e => (hav e).1) (fun e => (hav e).2)
    (fun e => (hleft e).2.2.1) (fun e => (hright e).2.2.1.symm)
  have hp := hroutes _ J (budget_after_marking_roots root hε hb) _ _
    (compatible_lower_order hLL hreq)
  exact subdivision_of_interiorPartition hL hc hleft hright hp

theorem incidence_order_ceiling {α : ℝ} (hα : 0 < α) (L : ℕ) :
    4 ≤ α * ((max L ⌈4 / α⌉₊ : ℕ) : ℝ) := by
  have hm : (⌈4 / α⌉₊ : ℝ) ≤ ((max L ⌈4 / α⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast le_max_right L ⌈4 / α⌉₊
  have h := (div_le_iff₀ hα).1 ((Nat.le_ceil (4 / α)).trans hm)
  simpa [mul_comm] using h

/-- A proof of the frozen path and cycle theorem gives the frozen rooted
subdivision theorem, with the same large-host threshold. -/
theorem e17_of_e12d (hr : E12d) : E17 := by
  intro α hα
  obtain ⟨ε, L, N, he, hL, hroutes⟩ := hr α hα
  refine ⟨min ε (α/2), max L ⌈4 / α⌉₊, N, lt_min he (half_pos hα),
    hL.trans (le_max_left _ _), ?_⟩
  intro n G hn hh
  obtain ⟨P, hP, hrP⟩ := hroutes n G hn hh
  exact ⟨P, hP, subdivisionsAt_of_routesAt hh hα (min_le_left _ _)
    (min_le_right _ _) (hL.trans (le_max_left _ _)) (le_max_left _ _)
    (incidence_order_ceiling hα L) hrP⟩

end DenseVTSpanning
