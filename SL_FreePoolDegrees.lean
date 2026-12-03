module

public import SL_F03Statements
public import SL_FiniteTails

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The full opposite half of a paired block or the full ordinary block. -/
def coreTargets (P : Partition n) (u : V n) : Finset (V n) :=
  Finset.univ.filter (Internal P u)

/-- Sufficient space in the opposite physical side after removing unavailable
vertices and reserving the cap on incident faults. -/
def physicalPoolRoom (P : Partition n) (u : V n) (e : I ↪ V n) (c : ℝ) (k : ℕ) : Prop :=
  Finset.univ.map e ⊆ coreTargets P u ∧
    2*((((coreTargets P u \ Finset.univ.map e).card : ℕ) : ℝ)+c+1) ≤ (k : ℝ)

/-- Counting losses for one physical row, also when its source is an anchor
outside the indexed sample. The omitted predicate can be a diagonal or its
transpose. Only its cardinality in this row is charged. -/
theorem retained_physical_row_degree (G J : SimpleGraph (V n)) (P : Partition n)
    (u : V n) (pool : Finset (V n)) (omitted : V n → Prop) [DecidablePred omitted]
    (j : ℕ) (hside : pool ⊆ coreTargets P u)
    (hf : (Finset.univ.filter (fun v => J.Adj u v ∧ Internal P u v)).card ≤ j)
    (ho : (pool.filter omitted).card ≤ 1) :
    let live := pool.filter (fun v => G.Adj u v ∧ ¬ J.Adj u v ∧ ¬ omitted v)
    CoreDegree G P u ≤ live.card + (coreTargets P u \ pool).card + j + 1 ∧
    live.card ≤ CoreDegree G P u := by
  classical
  let base := Finset.univ.filter (fun v => G.Adj u v ∧ Internal P u v)
  let bad := Finset.univ.filter (fun v => J.Adj u v ∧ Internal P u v)
  let live := pool.filter (fun v => G.Adj u v ∧ ¬ J.Adj u v ∧ ¬ omitted v)
  change base.card ≤ live.card + (coreTargets P u \ pool).card + j + 1 ∧ live.card ≤ base.card
  have hsub : base ⊆ ((live ∪ (coreTargets P u \ pool)) ∪ bad) ∪ pool.filter omitted := by
    intro v hv
    obtain ⟨hg,hi⟩ := (Finset.mem_filter.mp hv).2
    by_cases hp : v ∈ pool
    · by_cases he : J.Adj u v
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hi⟩))
      · by_cases hO : omitted v
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,hO⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hp,hg,he,hO⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hp⟩)))
  constructor
  · have h₀ := Finset.card_le_card hsub
    have h₁ := Finset.card_union_le ((live ∪ (coreTargets P u \ pool)) ∪ bad) (pool.filter omitted)
    have h₂ := Finset.card_union_le (live ∪ (coreTargets P u \ pool)) bad
    have h₃ := Finset.card_union_le live (coreTargets P u \ pool)
    change bad.card ≤ j at hf
    omega
  · apply Finset.card_le_card
    intro v hv
    obtain ⟨hp,hg,_,_⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, (Finset.mem_filter.mp (hside hp)).2⟩

/-- On the common pool of indices the degree mean is between k/(2m) and k/m
when the absent opposite vertices, the internal incident faults, and the
omitted diagonal together cost at most half the core degree. -/
theorem physical_pool_degree_mean [Nonempty I] (G J : SimpleGraph (V n)) (P : Partition n)
    (u : V n) (e : I ↪ V n) (excluded : V n → Prop) [DecidablePred excluded] (j k : ℕ)
    (hk : CoreDegree G P u = k)
    (hside : Finset.univ.map e ⊆ coreTargets P u)
    (hf : (Finset.univ.filter (fun v => J.Adj u v ∧ Internal P u v)).card ≤ j)
    (ho : ((Finset.univ.map e).filter excluded).card ≤ 1)
    (hbudget : 2*((coreTargets P u \ Finset.univ.map e).card+j+1) ≤ k) :
    let w := fun i : I => if G.Adj u (e i) ∧ ¬ J.Adj u (e i) ∧ ¬ excluded (e i) then (1:ℝ) else 0
    let a := (k : ℝ) / (2*(Fintype.card I : ℝ))
    a ≤ populationMean w ∧ populationMean w ≤ 2*a := by
  classical
  let live (v : V n) := G.Adj u v ∧ ¬ J.Adj u v ∧ ¬ excluded v
  let pool := Finset.univ.map e
  let t := (pool.filter live).card
  have h := retained_physical_row_degree G J P u pool excluded j hside hf ho
  change CoreDegree G P u ≤ t + (coreTargets P u \ pool).card+j+1 ∧ t ≤ CoreDegree G P u at h
  rw [hk] at h
  change 2*((coreTargets P u \ pool).card+j+1) ≤ k at hbudget
  have hlo : k ≤ 2*t := by omega
  have hm : populationMean (fun i : I => if live (e i) then (1:ℝ) else 0) =
      (t : ℝ) / Fintype.card I := by
    unfold populationMean
    congr 1
    have ht : t = (Finset.univ.filter (fun i : I => live (e i))).card := by
      dsimp only [t,pool]
      simp only [Finset.filter_map, Finset.card_map]
      apply congrArg Finset.card
      ext i
      simp [Function.comp_apply]
    rw [ht,← Finset.sum_filter]
    simp
  dsimp only
  change (k : ℝ)/(2*(Fintype.card I : ℝ)) ≤ populationMean (fun i : I => if live (e i) then (1:ℝ) else 0) ∧ _
  rw [hm]
  have hpos : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hL : (k : ℝ) ≤ 2*t := by exact_mod_cast hlo
  have hU : (t : ℝ) ≤ k := by exact_mod_cast h.2
  let m := (Fintype.card I : ℝ)
  change (k : ℝ)/(2*m) ≤ (t:ℝ)/m ∧ (t:ℝ)/m ≤ 2*((k:ℝ)/(2*m))
  rw [← div_div, ← mul_div_assoc, show 2*((k:ℝ)/2) = k by ring]
  exact ⟨div_le_div_of_nonneg_right (by linarith only [hL]) hpos.le,
    div_le_div_of_nonneg_right hU hpos.le⟩

/-- The frozen fault budget supplies a single bound on the number of
incident internal faults for *all* physical rows, including the anchors. -/
theorem budget_internal_degree_witness {G J : SimpleGraph (V n)} {P : Partition n}
    {F : Finset (V n)} {ε : ℝ} {extra : ℕ} (h : Budget ε P G F J extra) :
    ∃ j : ℕ, (∀ u, (Finset.univ.filter (fun v => J.Adj u v ∧ Internal P u v)).card ≤ j) ∧
      ((F.card + extra + j : ℕ) : ℝ) ≤ ε*n := by
  obtain ⟨_, j, hj, hb⟩ := h
  refine ⟨j,hj,?_⟩
  dsimp only at hb
  refine le_trans ?_ hb
  exact_mod_cast Nat.le_add_right (F.card+extra+j) _

end
end DenseVTSpanning
