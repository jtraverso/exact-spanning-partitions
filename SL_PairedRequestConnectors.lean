module

public import SL_PairedRequestFlow
public import SL_RequestConnectorBudget
public import SL_RealizePhysicalTypes

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- For every compatible request, choose all required physical connector
edges simultaneously, on the previously fixed paired partition. The signed
equations, parity, local loads and fault avoidance hold for these same
choices. Auxiliary closing edges for layers with no connector type and
pairing the component ends into one circuit are separate routing steps. -/
theorem paired_request_physical_connectors {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ)) :
    ∃ (cap : Fin t → ℕ) (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n),
      (∑ i, cap i) = 2*F.card+1 ∧
      (∀ i, |(cap i:ℝ) - (2*(F.card:ℝ)+1)*R.order i/(n-F.card : ℕ)| < 1) ∧
      (∀ b, ∑ i, h i b = blockFaultDefect P F P.side b) ∧
      (∑ i, ∑ b, |h i b|) ≤ (t:ℤ)+4*F.card+2 ∧
      (∀ i, (∑ b, |h i b|)%2 = (R.order i:ℤ)%2 ∧ (∑ b, |h i b|) ≤ 1+2*(cap i:ℤ) ∧
        (∀ e, 0 < z i e ∧ (z i e:ℤ) ≤ 12*(∑ b, |h i b|)+13) ∧
        ∀ j, (∑ e, (z i e : ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
          (physicalConnectorSigns G P) e j) = 2*h i j - requestBlockEnds P R i j) ∧
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧ ¬ Internal P (out (j,false)) (out (j,true)) := by
  have hLpos : 0 < L := Nat.cast_pos.mp ((div_pos (by norm_num : (0:ℝ)<10000000) (pow_pos ha 6)).trans_le hL)
  obtain ⟨cap,hcap,hclose⟩ := proportional_fault_capacities hR hLpos
  obtain ⟨h,z,hbSum,hrow⟩ := paired_request_connector_counts hG hP hp hR cap hcap.ge
  have capZ : ∑ i, (cap i : ℤ) = 2*(F.card:ℤ)+1 := by exact_mod_cast hcap
  have htotal : (∑ i, ∑ b, |h i b|) ≤ (t:ℤ)+4*F.card+2 := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hrow i).2.1)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,capZ,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
    linarith only [hs]
  have loads (e) : (∑ i, z i e) ≤ 25*t+48*F.card+24 := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ((hrow i).2.2.1 e).2)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hs
    have hload : (∑ i, (z i e : ℤ)) ≤ 25*(t:ℤ)+48*F.card+24 := by linarith only [htotal,hs]
    exact_mod_cast hload
  obtain ⟨out,hout,hedge⟩ := realize_layer_connector_counts J hG hP F (Terminals R).toFinset z _
    loads (paired_request_connector_room hP hp hR hb ha ha1 hε hL)
  exact ⟨cap,h,z,out,hcap,hclose,hbSum,htotal,hrow,hout,hedge⟩

end
end DenseVTSpanning
