module

public import SL_ConnectorRoom
public import SL_ResidualQuotas

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Allocate exactly two fault moves per faulty vertex plus one. Rounding
in proportion to the surviving component orders bounds every local allowance. -/
theorem proportional_fault_capacities {n t L : ℕ} {G : SimpleGraph (V n)}
    {F : Finset (V n)} {R : Request n t} (hR : Compatible G F L R) (hL : 0 < L) :
    ∃ cap : Fin t → ℕ, (∑ i, cap i) = 2*F.card+1 ∧ ∀ i,
      |(cap i:ℝ) - (2*(F.card:ℝ)+1)*R.order i/(n-F.card : ℕ)| < 1 := by
  let M := n-F.card
  have hsum : (∑ i, R.order i) = M := by have h := hR.2.2.1; dsimp [M]; omega
  let i₀ : Fin t := ⟨0,hR.1⟩
  have hm : 0 < M := (hL.trans_le (hR.2.1 i₀)).trans_le
    ((Finset.single_le_sum (fun i _ => Nat.zero_le (R.order i)) (Finset.mem_univ i₀)).trans_eq hsum)
  have hRsum : (∑ i, (R.order i : ℝ)) = (M:ℝ) := by exact_mod_cast hsum
  apply round_residual_quotas (fun i => (2*(F.card:ℝ)+1)*R.order i/M) _ (fun i => by positivity)
  rw [← Finset.sum_div,← Finset.mul_sum,hRsum,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hm).ne']
  push_cast <;> rfl

/-- A cubic fault fraction and a sixth-power minimum component order pay the
simultaneous choice of all physical connector endpoints, including the
original terminals and the endpoints needed to avoid faulty connector edges. -/
theorem paired_request_connector_room {n t L extra : ℕ} {G J : SimpleGraph (V n)} {α ε : ℝ}
    {P : Partition n} {F : Finset (V n)} {R : Request n t}
    (hP : Admissible α G P) (hp : P.paired = true) (hR : Compatible G F L R)
    (hb : Budget ε P G F J extra) (ha : 0 < α) (ha1 : α ≤ 1)
    (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ)) :
    2*(connectorCellCount P)^2*(F.card+(Terminals R).toFinset.card+(connectorFaultEdges P J).card
      +4*connectorCellCount P*(25*t+48*F.card+24)) < n := by
  let x := (α^3*n)/10000000
  have hlen : t*L ≤ n := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin t) _ => hR.2.1 i)
    have h' : t*L ≤ ∑ i, R.order i := by simpa [nsmul_eq_mul] using h
    have hg := hR.2.2.1
    omega
  have htR : 1 ≤ (t:ℝ) := by exact_mod_cast hR.1
  have htL : (t:ℝ)*(L:ℝ) ≤ n := by exact_mod_cast hlen
  have hbase := (div_le_iff₀ (pow_pos ha 6)).mp hL
  have h6 : α^6 ≤ α^3 := by
    have := pow_le_pow_left₀ ha.le ha1 3
    nlinarith only [mul_nonneg (pow_nonneg ha.le 3) (show 0 ≤ 1-α^3 by simpa using sub_nonneg.mpr this)]
  have htx : (t:ℝ) ≤ x := by
    dsimp [x]
    nlinarith only [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg t : (0:ℝ)≤t),
      mul_le_mul_of_nonneg_right htL (pow_nonneg ha.le 6),
      mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg n : (0:ℝ)≤n)]
  obtain ⟨j,_,hbad⟩ := hb.2
  change ((F.card+extra+j+(connectorFaultEdges P J).card : ℕ):ℝ) ≤ ε*n at hbad
  push_cast at hbad
  have hfx : (F.card:ℝ)+(connectorFaultEdges P J).card ≤ x := by
    dsimp [x]
    linarith only [hbad,mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      Nat.cast_nonneg extra (α := ℝ),Nat.cast_nonneg j (α := ℝ)]
  have hf : (F.card:ℝ) ≤ x := by linarith only [hfx,Nat.cast_nonneg (connectorFaultEdges P J).card (α := ℝ)]
  have htms : ((Terminals R).toFinset.card:ℝ) ≤ 2*t := by exact_mod_cast request_terminal_count_le R
  have hx : 1 ≤ x := htR.trans htx
  have hxn : 0 ≤ x := by linarith
  have hz : 25*(t:ℝ)+48*F.card+24 ≤ 97*x := by linarith only [htx,hx,hf]
  have hn : 0 < n := by
    by_contra! he
    have hn : n=0 := Nat.eq_zero_of_le_zero he
    norm_num [x,hn] at hx
  apply host_connector_cubic_room hP ha hn hb
  · linarith only [hε,pow_pos ha 3]
  · dsimp only [x] at htx
    linarith only [htms,htx,mul_nonneg (pow_nonneg ha.le 3) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · push_cast
    dsimp only [x] at hz
    linarith only [hz,mul_nonneg (pow_nonneg ha.le 3) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end
end DenseVTSpanning
