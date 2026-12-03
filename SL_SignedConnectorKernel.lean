module

public import SL_PairedConnectorSupport

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

def encodedConnectorGraph (G : SimpleGraph (V n)) (P : Partition n) :
    SimpleGraph (Fin (Fintype.card (Fin P.r × Bool))) where
  Adj u v := v ≠ u ∧ connectorSupport G P ((Fintype.equivFin _).symm u) ((Fintype.equivFin _).symm v)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,by
    obtain ⟨x,y,hx,hy,he,hni⟩ := h.2
    exact ⟨y,x,hy,hx,he.symm,fun q => hni ⟨q.1.symm,fun hp => Ne.symm (q.2 hp)⟩⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem encodedConnector_degree (G : SimpleGraph (V n)) (P : Partition n) (c : Fin P.r × Bool) :
    (encodedConnectorGraph G P).degree (Fintype.equivFin _ c) =
      (Finset.univ.filter (fun d => d ≠ c ∧ connectorSupport G P c d)).card := by
  let E := Fintype.equivFin (Fin P.r × Bool)
  let H := encodedConnectorGraph G P
  change H.degree (E c) = _
  rw [← H.card_neighborFinset_eq_degree,H.neighborFinset_eq_filter]
  refine Finset.card_bij (fun v _ => E.symm v) ?_ ?_ ?_
  · intro v hv
    have q := (Finset.mem_filter.mp hv).2
    change v ≠ E c ∧ connectorSupport G P (E.symm (E c)) (E.symm v) at q
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => q.1 ?_,by simpa only [E.symm_apply_apply] using q.2⟩
    exact (E.apply_symm_apply v).symm.trans (congrArg E h)
  · intro u _ v _ h
    exact E.symm.injective h
  · intro v hv
    obtain ⟨hne,hs⟩ := (Finset.mem_filter.mp hv).2
    refine ⟨E v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,E.symm_apply_apply _⟩
    change E v ≠ E c ∧ connectorSupport G P (E.symm (E c)) (E.symm (E v))
    exact ⟨fun h => hne (E.injective h),by simpa only [E.symm_apply_apply] using hs⟩

/-- The sum of all unordered nonloop connector columns (each counted once)
and all same-cell connector columns (one per available loop) vanishes
coordinatewise. Thus a common positive offset preserves every signed demand. -/
theorem physical_connector_unit_kernel {G : SimpleGraph (V n)} {P : Partition n} {α : ℝ}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true) (i : Fin P.r) :
    let E := Fintype.equivFin (Fin P.r × Bool)
    let H := encodedConnectorGraph G P
    let w := fun c : Fin P.r × Bool => if c.1 = i then Sign c.2 else 0
    (∑ e ∈ EdgePairs H, (w (E.symm e.1) + w (E.symm e.2))) +
      (∑ c : Fin P.r × Bool, if connectorSupport G P c c then 2*w c else 0) = 0 := by
  intro E H w
  rw [edgePairs_sum_end_weights H (fun z => w (E.symm z)),← E.sum_comp
    (fun z => (H.degree z : ℤ) * w (E.symm z))]
  simp only [E.symm_apply_apply]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ c : Fin P.r × Bool, (connectorValence G P c : ℤ)*w c := by
      apply Finset.sum_congr rfl
      intro c _
      rw [show H.degree (E c) = _ from encodedConnector_degree G P c]
      by_cases h : connectorSupport G P c c <;> simp [connectorValence,h,add_mul]
    _ = ∑ b : Bool, Sign b * (connectorValence G P (i,b) : ℤ) := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ j : Fin P.r, if j = i then (∑ b : Bool, Sign b * (connectorValence G P (i,b) : ℤ)) else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j=i <;> simp [w,hj,mul_comm]
        _ = _ := by simp
    _ = _ := paired_connector_valence_balance hG hP hp i

end
end DenseVTSpanning
