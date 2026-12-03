module

public import SL_OrdinaryPlan
public import SL_RealizePhysicalTypes
public import SL_ConnectorRoom

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- The ordinary parity correction costs at most three copies per type per
component. Its physical realization needs only an inverse cubic order bound. -/
theorem ordinary_request_connector_room {n t L extra : ℕ} {G J : SimpleGraph (V n)}
    {α ε : ℝ} {P : Partition n} {F : Finset (V n)} {R : Request n t}
    (hP : Admissible α G P) (hR : Compatible G F L R)
    (hb : Budget ε P G F J extra) (ha : 0 < α)
    (hε : ε ≤ α^3/2048) (hL : 4096/α^3 ≤ (L:ℝ)) :
    2*(connectorCellCount P)^2*(F.card+(Terminals R).toFinset.card+(connectorFaultEdges P J).card
      +4*connectorCellCount P*(3*t)) < n := by
  have hlen : t*L ≤ n := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin t) _ => hR.2.1 i)
    have hs' : t*L ≤ ∑ i, R.order i := by simpa [nsmul_eq_mul] using hs
    have := hR.2.2.1
    omega
  have hLpos : 0 < L := Nat.cast_pos.mp ((div_pos (by norm_num : (0:ℝ)<4096)
    (pow_pos ha 3)).trans_le hL)
  have hn := (Nat.mul_pos hR.1 hLpos).trans_le hlen
  have ht : (t:ℝ)*4096 ≤ α^3*n := by
    have hbase := (div_le_iff₀ (pow_pos ha 3)).mp hL
    have hreal : (t:ℝ)*L ≤ n := by exact_mod_cast hlen
    nlinarith only [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg t : (0:ℝ)≤t),
      mul_le_mul_of_nonneg_right hreal (pow_nonneg ha.le 3)]
  apply host_connector_cubic_room hP ha hn hb hε
  · have htm : ((Terminals R).toFinset.card:ℝ) ≤ 2*t := by exact_mod_cast request_terminal_count_le R
    linarith only [ht,htm]
  · push_cast
    linarith only [ht,Nat.cast_nonneg t (α := ℝ)]

/-- For a compatible ordinary request, realize the parity-corrected table by
disjoint surviving edges, retaining the actual endpoint block of every copy. -/
theorem ordinary_request_physical_connectors {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (_hp : P.paired = false)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (hε : ε ≤ α^3/2048) (hL : 4096/α^3 ≤ (L:ℝ)) :
    ∃ (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n),
      (∀ i e, 2 ≤ z i e ∧ z i e ≤ 3) ∧ (∀ e, (∑ i, z i e) ≤ 3*t) ∧
      (∀ i, R.ends i = none → ∀ e, z i e = 2) ∧
      (∀ i b, ((∑ e, z i e * ordinaryConnectorIncidence G P e b) +
        ordinaryRequestBlockEnds P R i b) % 2 = 0) ∧
      (∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true)) := by
  obtain ⟨z,hz,ht,hc,hpar⟩ := ordinary_request_connector_counts hG hP R
  obtain ⟨out,ho,he⟩ := realize_layer_connector_counts J hG hP F (Terminals R).toFinset z
    (3*t) ht (ordinary_request_connector_room hP hR hb ha hε hL)
  exact ⟨z,out,hz,ht,hc,hpar,fun w => ⟨congrArg Prod.fst (ho w).1,(ho w).2⟩,he⟩

end
end DenseVTSpanning
