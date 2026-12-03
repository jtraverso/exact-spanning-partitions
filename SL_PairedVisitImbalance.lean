module

public import SL_VisitEndpointInjectivity

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 800000 in
/-- For the actual visits in one block the number of positive same-side pairs
minus the number of negative ones is the allocated signed deficit. -/
theorem paired_visit_same_side_difference {n k : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    (R : Request n k) (z : Fin k → PhysicalConnectorType G P → ℕ)
    (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (i : Fin k)
    (hp : P.paired = true)
    (coord : ∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2)
    (r : RequestVisitDart R z i) (t : List (RequestVisitDart R z i))
    (chain : (r::(t++[r])).IsChain (terminalDartStep (fun w => P.block (requestVisitVertex R z out i w))))
    (hn : ((r::t).map Prod.fst).Nodup) (hcov : ∀ e, e ∈ (r::t).map Prod.fst)
    (b : Fin P.r) (h : ℤ)
    (bal : (∑ e, (z i e : ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
      (physicalConnectorSigns G P) e b) = 2*h - requestBlockEnds P R i b) :
    let K := requestBlockVisits R z out i r t b
    let side := fun q d => P.side (requestVisitVertex R z out i (visitEndpointSlot q d))
    ((K.filter (fun q => side q false = true ∧ side q true = true)).card : ℤ) -
      ((K.filter (fun q => side q false = false ∧ side q true = false)).card : ℤ) = h := by
  classical
  intro K side
  let E := ConnectorVisitEdge G P (z i) (R.ends i)
  let Q := (dartVisitPairs r t r).toFinset
  let f := requestVisitVertex R z out i
  let cell := connectorVisitCell G P (z i) (R.ends i)
  let weight (d : E × Bool) : ℤ := if b = P.block (f d) then Sign (P.side (f d)) else 0
  have physical (d : E × Bool) : (P.block (f d),P.side (f d)) = cell d := by
    rcases d with ⟨u,s⟩
    rcases u with v|w
    · simpa only [f,cell,requestVisitVertex,connectorVisitCell,connectorCell,hp,Bool.true_and] using coord (⟨v.1,i,v.2⟩,s)
    · rfl
  have total : (∑ d : E × Bool, weight d) = 2*h := by
    have ex : extraTerminalBalance P (R.ends i) b = requestBlockEnds P R i b := by
      cases he : R.ends i with
      | none => simp [extraTerminalBalance,requestBlockEnds,he]
      | some w => rcases w with ⟨a,c⟩; simp [extraTerminalBalance,requestBlockEnds,he]
    have he := connector_visit_signed_sum G P (z i) (R.ends i) b
    rw [bal,ex] at he
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ e : E, quotientSignedColumn (fun e s => (cell (e,s)).1)
          (fun e s => Sign (cell (e,s)).2) e b := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [Fintype.sum_bool,weight,quotientSignedColumn,← physical] <;> omega
      _ = 2*h := by simpa only [sub_add_cancel] using he
  let reidx := Equiv.ofBijective
    (fun w : ↥Q × Bool => visitEndpointSlot w.1.val w.2) (closed_dart_visit_slots_bijective r t hn hcov)
  have reordered : (∑ q ∈ Q, (weight (visitEndpointSlot q false) + weight (visitEndpointSlot q true))) = 2*h := by
    have hs := (reidx.sum_comp weight).trans total
    rw [Fintype.sum_prod_type] at hs
    simp only [Fintype.sum_bool,reidx,Equiv.ofBijective_apply] at hs
    rw [← Finset.sum_coe_sort]
    refine Eq.trans ?_ hs
    apply Finset.sum_congr rfl
    intro q _
    first | rfl | exact add_comm _ _
  have localSum : (∑ q ∈ K, (Sign (side q false) + Sign (side q true))) = 2*h := by
    change (∑ q ∈ Q.filter (fun q => P.block (f (visitEndpointSlot q false)) = b),
      (Sign (side q false) + Sign (side q true))) = 2*h
    rw [Finset.sum_filter]
    refine Eq.trans ?_ reordered
    apply Finset.sum_congr rfl
    intro q hq
    have eq : P.block (f (visitEndpointSlot q false)) = P.block (f (visitEndpointSlot q true)) :=
      dart_visit_chain_blocks (fun d => P.block (f d)) (fun d => P.block (f (d.1,!d.2)))
        r r t chain q (List.mem_toFinset.mp hq)
    by_cases hb : P.block (f (visitEndpointSlot q false)) = b
    · have hc := eq.symm.trans hb
      simp only [if_pos hb,weight,if_pos hb.symm,if_pos hc.symm] <;> rfl
    · have hx : b ≠ P.block (f (visitEndpointSlot q false)) := Ne.symm hb
      have hy : b ≠ P.block (f (visitEndpointSlot q true)) := fun he => hx (he.trans eq.symm)
      simp [weight,hb,hx,hy]
  have formula : 2 * (((K.filter (fun q => side q false = true ∧ side q true = true)).card : ℤ) -
      ((K.filter (fun q => side q false = false ∧ side q true = false)).card : ℤ)) =
      ∑ q ∈ K, (Sign (side q false) + Sign (side q true)) := by
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    cases h0 : side q false <;> cases h1 : side q true <;> norm_num [h0,h1,Sign]
  omega

end
end DenseVTSpanning
