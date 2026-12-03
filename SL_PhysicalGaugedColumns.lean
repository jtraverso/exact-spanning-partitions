module

public import SL_PhysicalConnectorTypes
public import SL_ConnectorGauge

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}

private theorem gauge_product (σ : Fin P.r → Bool) (c : Fin P.r × Bool) :
    Sign (σ c.1)*Sign c.2 = Sign (connectorCellGauge P σ c) := by
  unfold connectorCellGauge
  cases σ c.1 <;> cases c.2 <;> norm_num [Sign]

/-- The actual column sum in a gauge is precisely the sum of its two
physical fine-cell signs after the blockwise flips. -/
theorem physical_gauged_column_total (σ : Fin P.r → Bool) (e : PhysicalConnectorType G P) :
    (∑ j, Sign (σ j)*quotientSignedColumn (physicalConnectorEnds G P) (physicalConnectorSigns G P) e j) =
      Sign (connectorCellGauge P σ (physicalConnectorCell G P e false)) +
      Sign (connectorCellGauge P σ (physicalConnectorCell G P e true)) := by
  rw [quotient_gauged_column_sum]
  exact congrArg₂ (·+·) (gauge_product σ _) (gauge_product σ _)

/-- Testing all canonical unordered connector columns is equivalent to
testing properness of this particular physical colouring. -/
theorem physical_gauge_zero_iff_colouring (hp : P.paired = true) (σ : Fin P.r → Bool) :
    (∀ e : PhysicalConnectorType G P,
      (∑ j, Sign (σ j)*quotientSignedColumn (physicalConnectorEnds G P) (physicalConnectorSigns G P) e j) = 0) ↔
      Colouring G (connectorGaugeColour P σ) := by
  rw [connector_gauge_iff_zero_columns hp σ]
  constructor
  · intro h c d hs
    obtain ⟨e,b,hc,hd⟩ := physical_connector_type_of_support G P hs
    have z := h e
    rw [physical_gauged_column_total] at z
    cases b with
    | false =>
      change physicalConnectorCell G P e true = d at hd
      rwa [hc,hd] at z
    | true =>
      change physicalConnectorCell G P e false = d at hd
      rw [hc,hd,add_comm] at z
      exact z
  · intro h e
    rw [physical_gauged_column_total]
    exact h _ _ (physical_connector_type_supported G P e)

/-- For every integral ±1 gauge on a nonbipartite paired host the actual
edge-type matrix contains an exceptional signed column of total ±2. -/
theorem actual_exceptional_signed_column (hp : P.paired = true) (hn : ¬ ∃ s, Colouring G s)
    (γ : Fin P.r → ℤ) (hγ : ∀ j, |γ j| = 1) :
    ∃ e : PhysicalConnectorType G P,
      (∑ j, γ j*quotientSignedColumn (physicalConnectorEnds G P) (physicalConnectorSigns G P) e j) = 2 ∨
      (∑ j, γ j*quotientSignedColumn (physicalConnectorEnds G P) (physicalConnectorSigns G P) e j) = -2 := by
  let σ (j : Fin P.r) := decide (γ j = 1)
  have sign (j : Fin P.r) : γ j = Sign (σ j) := by
    have h := hγ j
    by_cases hp : 0 ≤ γ j
    · rw [abs_of_nonneg hp] at h
      simp [σ,h,Sign]
    · rw [abs_of_neg (lt_of_not_ge hp)] at h
      have he : γ j = -1 := by omega
      simp [σ,he,Sign]
  obtain ⟨c,d,hs,h⟩ := nonbipartite_exceptional_connector hp hn σ
  obtain ⟨e,b,hc,hd⟩ := physical_connector_type_of_support G P hs
  refine ⟨e,?_⟩
  simp_rw [sign,physical_gauged_column_total]
  cases b with
  | false =>
    change physicalConnectorCell G P e true = d at hd
    rwa [hc,hd]
  | true =>
    change physicalConnectorCell G P e false = d at hd
    rwa [hc,hd,add_comm]

end
end DenseVTSpanning
