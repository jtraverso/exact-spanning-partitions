module

public import SL_ConnectorVisitOrder
public import SL_VirtualConnectorCut
public import SL_OrdinaryRequestQuotas
public import SL_PairedRequestQuotas

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {n t : ℕ} {G : SimpleGraph (V n)} {P : Partition n}

/-- The physical endpoint of a selected connector copy, or of the original
virtual edge. The Boolean coordinate is its entry end. -/
def requestVisitVertex (R : Request n t)
    (z : Fin t → PhysicalConnectorType G P → ℕ) (out : PhysicalConnectorCopies G P z × Bool ↪ V n)
    (i : Fin t) : ConnectorVisitEdge G P (z i) (R.ends i) × Bool → V n
  | (.inl u,s) => out (⟨u.1,i,u.2⟩,s)
  | (.inr a,s) => if s then a.val.2 else a.val.1

/-- Start at the virtual edge, traversed from the second original endpoint
to the first. Its deletion leaves one occurrence of each real connector;
the intervening local pairs lie in their actual physical blocks. -/
def PhysicalPathVisitOrder (R : Request n t)
    (z : Fin t → PhysicalConnectorType G P → ℕ) (out : PhysicalConnectorCopies G P z × Bool ↪ V n)
    (i : Fin t) : Prop :=
  let E := ConnectorVisitEdge G P (z i) (R.ends i)
  let block := fun w : E × Bool => P.block (requestVisitVertex R z out i w)
  ∃ (v : ↥(R.ends i).toFinset) (tail : List (E × Bool)),
    let root : E × Bool := (.inr v,true)
    (root :: (tail ++ [root])).IsChain (terminalDartStep block) ∧
    (tail.map Prod.fst).Nodup ∧ ∀ e : E, e ∈ tail.map Prod.fst ↔ e ≠ .inr v

/-- Cut a physical tour at its prescribed virtual edge, retaining every connector once. -/
theorem physical_visit_order_at_virtual (R : Request n t) (i : Fin t)
    (z : Fin t → PhysicalConnectorType G P → ℕ) (out : PhysicalConnectorCopies G P z × Bool ↪ V n)
    (path : R.ends i ≠ none)
    (hout : ∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2)
    (order : let E := ConnectorVisitEdge G P (z i) (R.ends i)
      let block := fun w : E × Bool => (connectorVisitCell G P (z i) (R.ends i) w).1
      ∃ (r : E × Bool) (ts : List (E × Bool)),
        (r :: (ts ++ [r])).IsChain (terminalDartStep block) ∧
        ((r::ts).map Prod.fst).Nodup ∧ ∀ e : E, e ∈ (r::ts).map Prod.fst) :
    PhysicalPathVisitOrder R z out i := by
  classical
  let E := ConnectorVisitEdge G P (z i) (R.ends i)
  let block := fun w : E × Bool => (connectorVisitCell G P (z i) (R.ends i) w).1
  have eq : (fun w : E × Bool => P.block (requestVisitVertex R z out i w)) = block := by
    funext w
    rcases w with ⟨u,s⟩
    cases u with
    | inl u => exact hout (⟨u.1,i,u.2⟩,s)
    | inr v => rfl
  have existsV : (R.ends i).toFinset.Nonempty := by
    cases hv : R.ends i with
    | none => exact (path hv).elim
    | some w => exact ⟨w,by simp⟩
  obtain ⟨v,hv⟩ := existsV
  let v' : ↥(R.ends i).toFinset := ⟨v,hv⟩
  obtain ⟨r,ts,hc,hn,hs⟩ := order
  have reverseStep (u w : E × Bool) (h : terminalDartStep block u w) :
      terminalDartStep block (w.1,!w.2) (u.1,!u.2) := by
    simpa only [terminalDartStep,Bool.not_not,Prod.mk.eta] using h.symm
  obtain ⟨tail,ht,hn',hm⟩ := cut_virtual_connector_tour (terminalDartStep block) reverseStep
    r ts hc hn hs (Sum.inr v') true
  refine ⟨v',tail,?_,hn',hm⟩
  change ((Sum.inr v',true) :: (tail ++ [(Sum.inr v',true)])).IsChain
    (terminalDartStep (fun w => P.block (requestVisitVertex R z out i w)))
  rw [eq]
  exact ht

/-- Each unoriented connector copy contributes one incidence for each dart
at the block, including both incidences of a loop. -/
theorem connector_visit_unsigned_degree (G : SimpleGraph (V n)) (P : Partition n)
    (z : PhysicalConnectorType G P → ℕ) (aux : Option (V n × V n)) (b : Fin P.r) :
    terminalDartDegree (fun w => (connectorVisitCell G P z aux w).1) b =
      (∑ e, z e * ordinaryConnectorIncidence G P e b) +
      (match aux with
        | none => 0
        | some (v,w) => (if b=P.block v then 1 else 0) + (if b=P.block w then 1 else 0)) := by
  classical
  have ind (x y : Fin P.r) : terminalBlockIndicator x y = (if y=x then 1 else 0) := by
    by_cases he : x=y
    · subst y; rfl
    · simp [terminalBlockIndicator,he,Ne.symm he]
  simp only [terminalDartDegree,ConnectorVisitEdge]
  conv_lhs =>
    rw [Fintype.sum_sum_type]
    lhs
    rw [Fintype.sum_sigma]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    change (∑ _ : Fin (z e), (terminalBlockIndicator (physicalConnectorEnds G P e false) b +
      terminalBlockIndicator (physicalConnectorEnds G P e true) b)) = _
    simp [ind,ordinaryConnectorIncidence,nsmul_eq_mul]
  · let value (w : V n × V n) :=
      terminalBlockIndicator (P.block w.1) b + terminalBlockIndicator (P.block w.2) b
    change (∑ w : ↥aux.toFinset, value w.val) = _
    rw [Finset.sum_coe_sort]
    cases aux <;> simp [value,ind]

private theorem ordinary_visit_order (hG : Host α G) (hP : Admissible α G P)
    (R : Request n t) (i : Fin t) (z : Fin t → PhysicalConnectorType G P → ℕ)
    (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (path : R.ends i ≠ none)
    (positive : ∀ e, 0 < z i e)
    (hout : ∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2)
    (parity : ∀ b, ((∑ e, z i e * ordinaryConnectorIncidence G P e b) +
      ordinaryRequestBlockEnds P R i b) % 2 = 0) :
    PhysicalPathVisitOrder R z out i := by
  classical
  apply physical_visit_order_at_virtual R i z out path hout
  let E := ConnectorVisitEdge G P (z i) (R.ends i)
  let block := fun w : E × Bool => (connectorVisitCell G P (z i) (R.ends i) w).1
  letI : Nonempty E := by
    have hv : (R.ends i).toFinset.Nonempty := by
      cases he : R.ends i with
      | none => exact (path he).elim
      | some w => exact ⟨w,by simp⟩
    obtain ⟨w,hw⟩ := hv
    exact ⟨Sum.inr ⟨w,hw⟩⟩
  apply terminal_euler_order block
  · intro b
    apply Nat.even_iff.mpr
    rw [connector_visit_unsigned_degree]
    exact parity b
  · apply physical_connector_darts_connected hG hP
    intro e
    exact ⟨Sum.inl ⟨e,⟨0,positive e⟩⟩,fun _ => rfl⟩

/-- The actual ordinary connector family has a rooted tour in each layer
of an all-path request, with the very same row and column quota witnesses. -/
theorem ordinary_located_path_request_quota_visits {L extra : ℕ} {α ε : ℝ}
    {J : SimpleGraph (V n)} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = false)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra) (ha : 0 < α)
    (ha1 : α ≤ 1) (hε : ε ≤ α^3/2048) (hL : 4096/α^3 ≤ (L:ℝ))
    (paths : ∀ i, R.ends i ≠ none) :
    ∃ (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (s : Fin t → Fin P.r → ℕ),
      let T := componentBlockTerminals z out R
      (∀ i, PhysicalPathVisitOrder R z out i) ∧
      (∀ i, (∑ b, s i b) + (∑ b, (T i b).card) = R.order i) ∧
      (∀ b, (∑ i, s i b) + (∑ i, (T i b).card) + (F.filter (fun v => P.block v=b)).card =
        (Finset.univ.filter (fun v => P.block v=b)).card) ∧
      (∀ i b, (R.order i:ℝ)/(16*(P.r:ℝ)) ≤ (s i b:ℝ)) ∧
      (∀ i e, 0 < z i e ∧ z i e ≤ 3) ∧
      (∀ i b, (T i b).card ≤ 6*P.r+2) ∧
      (∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true)) := by
  obtain ⟨z,out,s,hr,hc,hl,hz,hpar,_,_,hout,good⟩ :=
    ordinary_request_free_quotas hG hP hp hR hb ha ha1 hε hL
  obtain ⟨hcard,_,_⟩ := component_block_terminals_spec z out hR hout
  refine ⟨z,out,s,?_,hr,hc,hl,fun i e => ⟨lt_of_lt_of_le (by decide) (hz i e).1,(hz i e).2⟩,fun i b => (hpar i b).2,hout,good⟩
  intro i
  apply ordinary_visit_order hG hP R i z out (paths i) (fun e => lt_of_lt_of_le (by decide) (hz i e).1)
    (fun w => (hout w).1)
  intro b
  rw [← hcard i b]
  exact (hpar i b).1


/-- In a paired host the signed column identity gives the tour on precisely
the copies selected by the quota theorem. No additional closing terminals
are required for a request of paths. -/
theorem paired_located_path_request_quota_visits {L extra : ℕ} {α ε : ℝ}
    {J : SimpleGraph (V n)} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ))
    (paths : ∀ i, R.ends i ≠ none) :
    ∃ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (m : ℕ)
      (s residual : Fin t → Fin P.r → ℕ),
      (∀ i, PhysicalPathVisitOrder R z out i) ∧ 2*P.r*m = n ∧
      (∀ i, 2*((∑ b, s i b) + (∑ b, (componentBlockTerminals z out R i b).card) + (∑ b, residual i b)) +
        (∑ b, (h i b).toNat) + (∑ b, (-h i b).toNat) = R.order i) ∧
      (∀ b, (∑ i, s i b) + fineFaultCount P F b true + fineFaultCount P F b false +
        (∑ i, (componentBlockTerminals z out R i b).card) +
        ((∑ i, (h i b).toNat) - fineFaultCount P F b false) = m) ∧
      (∀ i b, (R.order i:ℝ)/(16*(P.r:ℝ)) ≤ (s i b:ℝ)) ∧
      (∀ i e, 0 < z i e) ∧
      (∀ i b, (∑ e, (z i e:ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
        (physicalConnectorSigns G P) e b) = 2*h i b - requestBlockEnds P R i b) ∧
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true)) := by
  obtain ⟨h,z,out,m,size,hout,good,_,_,pos,bal,quota⟩ :=
    paired_request_free_quotas hG hP hp hR hb ha ha1 hε hL
  obtain ⟨s,residual,_,_,_,col,row,low⟩ := quota (fun _ _ => 0) (fun _ _ => by decide)
  refine ⟨h,z,out,m,s,residual,?_,size,?_,?_,low,pos,bal,hout,good⟩
  · intro i
    apply physical_visit_order_at_virtual R i z out (paths i) (fun w => congrArg Prod.fst (hout w).1)
    exact request_connector_visit_order hG hP R i (z i) (h i) (pos i) (Or.inr (paths i)) (bal i)
  · simpa only [Nat.add_zero] using row
  · simpa only [Nat.add_zero] using col


/-- Forget the connector coordinates and retain the ordinary visit and quota data. -/
theorem ordinary_path_request_quota_visits {L extra : ℕ} {α ε : ℝ}
    {J : SimpleGraph (V n)} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = false)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra) (ha : 0 < α)
    (ha1 : α ≤ 1) (hε : ε ≤ α^3/2048) (hL : 4096/α^3 ≤ (L:ℝ))
    (paths : ∀ i, R.ends i ≠ none) :
    ∃ (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (s : Fin t → Fin P.r → ℕ),
      let T := componentBlockTerminals z out R
      (∀ i, PhysicalPathVisitOrder R z out i) ∧
      (∀ i, (∑ b, s i b) + (∑ b, (T i b).card) = R.order i) ∧
      (∀ b, (∑ i, s i b) + (∑ i, (T i b).card) + (F.filter (fun v => P.block v=b)).card =
        (Finset.univ.filter (fun v => P.block v=b)).card) ∧
      (∀ i b, (R.order i:ℝ)/(16*(P.r:ℝ)) ≤ (s i b:ℝ)) ∧
      (∀ w, out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true)) := by
  obtain ⟨z,out,s,visits,row,col,low,_,_,hout,good⟩ :=
    ordinary_located_path_request_quota_visits hG hP hp hR hb ha ha1 hε hL paths
  exact ⟨z,out,s,visits,row,col,low,fun w => (hout w).2,good⟩

/-- Forget the fine-cell coordinates and retain the paired visit and quota data. -/
theorem paired_path_request_quota_visits {L extra : ℕ} {α ε : ℝ}
    {J : SimpleGraph (V n)} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ))
    (paths : ∀ i, R.ends i ≠ none) :
    ∃ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (m : ℕ)
      (s residual : Fin t → Fin P.r → ℕ),
      (∀ i, PhysicalPathVisitOrder R z out i) ∧ 2*P.r*m = n ∧
      (∀ i, 2*((∑ b, s i b) + (∑ b, (componentBlockTerminals z out R i b).card) + (∑ b, residual i b)) +
        (∑ b, (h i b).toNat) + (∑ b, (-h i b).toNat) = R.order i) ∧
      (∀ b, (∑ i, s i b) + fineFaultCount P F b true + fineFaultCount P F b false +
        (∑ i, (componentBlockTerminals z out R i b).card) +
        ((∑ i, (h i b).toNat) - fineFaultCount P F b false) = m) ∧
      (∀ i b, (R.order i:ℝ)/(16*(P.r:ℝ)) ≤ (s i b:ℝ)) ∧
      (∀ w, out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true)) := by
  obtain ⟨h,z,out,m,s,residual,visits,size,row,col,low,_,_,hout,good⟩ :=
    paired_located_path_request_quota_visits hG hP hp hR hb ha ha1 hε hL paths
  exact ⟨h,z,out,m,s,residual,visits,size,row,col,low,fun w => (hout w).2,good⟩

end
end DenseVTSpanning
