module

public import SL_HostTerminalEuler
public import SL_PairedRequestConnectors

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

/-- A visit edge remembers each selected copy separately. The optional pair
is the original virtual path edge or an actual one-block closing edge. -/
abbrev ConnectorVisitEdge (G : SimpleGraph (V n)) (P : Partition n)
    (z : PhysicalConnectorType G P → ℕ) (aux : Option (V n × V n)) :=
  (Σ t : PhysicalConnectorType G P, Fin (z t)) ⊕ ↥aux.toFinset

def connectorVisitCell (G : SimpleGraph (V n)) (P : Partition n)
    (z : PhysicalConnectorType G P → ℕ) (aux : Option (V n × V n)) :
    ConnectorVisitEdge G P z aux × Bool → Fin P.r × Bool
  | (.inl u,s) => physicalConnectorCell G P u.1 s
  | (.inr a,s) =>
    let v := if s then a.val.2 else a.val.1
    (P.block v,P.side v)

def extraTerminalBalance (P : Partition n) (aux : Option (V n × V n)) (b : Fin P.r) : ℤ :=
  match aux with
  | none => 0
  | some (v,w) => (if b=P.block v then Sign (P.side v) else 0) +
      (if b=P.block w then Sign (P.side w) else 0)

theorem connector_visit_signed_sum (G : SimpleGraph (V n)) (P : Partition n)
    (z : PhysicalConnectorType G P → ℕ) (aux : Option (V n × V n)) (b : Fin P.r) :
    let cell := connectorVisitCell G P z aux
    (∑ e : ConnectorVisitEdge G P z aux, quotientSignedColumn (fun e s => (cell (e,s)).1)
      (fun e s => Sign (cell (e,s)).2) e b) =
      (∑ t, (z t : ℤ)*quotientSignedColumn (physicalConnectorEnds G P) (physicalConnectorSigns G P) t b) +
        extraTerminalBalance P aux b := by
  classical
  intro cell
  let contribution (q : ConnectorVisitEdge G P z aux) : ℤ :=
    quotientSignedColumn (fun e s => (cell (e,s)).1) (fun e s => Sign (cell (e,s)).2) q b
  change (∑ q : (Σ t : PhysicalConnectorType G P, Fin (z t)) ⊕ ↥aux.toFinset, contribution q) = _
  conv_lhs =>
    rw [Fintype.sum_sum_type]
    lhs
    rw [Fintype.sum_sigma]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    change (∑ _ : Fin (z e), quotientSignedColumn (physicalConnectorEnds G P)
      (physicalConnectorSigns G P) e b) = _
    simp [nsmul_eq_mul]
  · let value (w : V n × V n) := (if b=P.block w.1 then Sign (P.side w.1) else 0) +
      (if b=P.block w.2 then Sign (P.side w.2) else 0)
    change (∑ w : ↥aux.toFinset, value w.val) = extraTerminalBalance P aux b
    rw [Finset.sum_coe_sort]
    cases aux <;> simp [extraTerminalBalance,value]

/-- Signed multiplicities from the connector allocation, plus the optional
original or auxiliary edge, produce an Euler order of the actual copies. -/
theorem assigned_connector_visit_order {α : ℝ} {G : SimpleGraph (V n)} {P : Partition n}
    (hG : Host α G) (hP : Admissible α G P) (z : PhysicalConnectorType G P → ℕ)
    (aux : Option (V n × V n)) (h : Fin P.r → ℤ) (positive : ∀ e, 0 < z e)
    (nonempty : Nonempty (PhysicalConnectorType G P) ∨ aux ≠ none)
    (balance : ∀ b, (∑ t, (z t : ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
      (physicalConnectorSigns G P) t b) = 2*h b-extraTerminalBalance P aux b) :
    let E := ConnectorVisitEdge G P z aux
    let block := fun w : E × Bool => (connectorVisitCell G P z aux w).1
    ∃ (root : E × Bool) (tail : List (E × Bool)), (root :: (tail ++ [root])).IsChain
      (terminalDartStep block) ∧ ((root::tail).map Prod.fst).Nodup ∧
      ∀ e : E, e ∈ (root::tail).map Prod.fst := by
  classical
  let cell := connectorVisitCell G P z aux
  letI : Nonempty (ConnectorVisitEdge G P z aux) := by
    rcases nonempty with ht | ha
    · obtain ⟨t⟩ := ht
      exact ⟨.inl ⟨t,⟨0,positive t⟩⟩⟩
    · cases he : aux with
      | none => exact (ha he).elim
      | some w => exact ⟨.inr ⟨w,by simp [he]⟩⟩
  apply physical_signed_terminal_order hG hP (fun w => (cell w).1) (fun w => (cell w).2)
  · intro e
    exact ⟨.inl ⟨e,⟨0,positive e⟩⟩,fun _ => rfl⟩
  · intro b
    refine ⟨h b,?_⟩
    rw [connector_visit_signed_sum G P z aux b,balance b]
    ring

/-- A core closing edge contributes two opposite terminal signs in the
same block, so the cycle's original signed equation remains exact. -/
theorem closing_connector_visit_order {α : ℝ} {G : SimpleGraph (V n)} {P : Partition n}
    (hG : Host α G) (hP : Admissible α G P) (z : PhysicalConnectorType G P → ℕ)
    (a b : V n) (same : P.block a=P.block b) (opp : P.side a≠P.side b)
    (h : Fin P.r → ℤ) (positive : ∀ e, 0 < z e)
    (balance : ∀ j, (∑ e, (z e : ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
      (physicalConnectorSigns G P) e j) = 2*h j) :
    let E := ConnectorVisitEdge G P z (some (a,b))
    let block := fun w : E × Bool => (connectorVisitCell G P z (some (a,b)) w).1
    ∃ (root : E × Bool) (tail : List (E × Bool)), (root :: (tail ++ [root])).IsChain
      (terminalDartStep block) ∧ ((root::tail).map Prod.fst).Nodup ∧
      ∀ e : E, e ∈ (root::tail).map Prod.fst := by
  apply assigned_connector_visit_order hG hP z (some (a,b)) h positive (Or.inr (by simp))
  intro j
  have zero : extraTerminalBalance P (some (a,b)) j=0 := by
    by_cases he : j=P.block b
    · cases ha : P.side a <;> cases hb : P.side b <;> simp [extraTerminalBalance,same,he,Sign,ha,hb] at * 
    · simp [extraTerminalBalance,same,he]
  simpa only [zero,sub_zero] using balance j

/-- The original requested ends supply exactly the virtual-edge column in
the signed balances already proved by the global allocation theorem. -/
theorem request_connector_visit_order {t : ℕ} {α : ℝ} {G : SimpleGraph (V n)} {P : Partition n}
    (hG : Host α G) (hP : Admissible α G P) (R : Request n t) (i : Fin t)
    (z : PhysicalConnectorType G P → ℕ) (h : Fin P.r → ℤ) (positive : ∀ e, 0 < z e)
    (nonempty : Nonempty (PhysicalConnectorType G P) ∨ R.ends i ≠ none)
    (balance : ∀ b, (∑ e, (z e : ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
      (physicalConnectorSigns G P) e b) = 2*h b-requestBlockEnds P R i b) :
    let E := ConnectorVisitEdge G P z (R.ends i)
    let block := fun w : E × Bool => (connectorVisitCell G P z (R.ends i) w).1
    ∃ (root : E × Bool) (tail : List (E × Bool)), (root :: (tail ++ [root])).IsChain
      (terminalDartStep block) ∧ ((root::tail).map Prod.fst).Nodup ∧
      ∀ e : E, e ∈ (root::tail).map Prod.fst :=
  assigned_connector_visit_order hG hP z (R.ends i) h positive nonempty balance

end
end DenseVTSpanning

