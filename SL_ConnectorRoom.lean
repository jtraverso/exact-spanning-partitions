module

public import SL_PhysicalConnector

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- The frozen global fault budget pays all noninternal faulty edges in the
connector selection. Two cubic-scale bounds on reservations and per-type
demand suffice uniformly for ordinary and paired host partitions. -/
theorem host_connector_cubic_room {n extra B : ℕ} {α ε : ℝ} {G J : SimpleGraph (V n)}
    {P : Partition n} {F D : Finset (V n)} (hP : Admissible α G P) (ha : 0 < α) (hn : 0 < n)
    (hfault : Budget ε P G F J extra) (hε : ε ≤ α^3/2048)
    (hD : (D.card:ℝ) ≤ α^3*n/2048) (hB : (B:ℝ) ≤ α^3*n/1024) :
    2*(connectorCellCount P)^2 *
      (F.card+D.card+(connectorFaultEdges P J).card+4*connectorCellCount P*B) < n := by
  let Q := connectorCellCount P
  let p := F.card+D.card+(connectorFaultEdges P J).card
  have hr : 0 < P.r := hP.1
  have hQ : 1 ≤ Q := by cases hp : P.paired <;> simp [Q,connectorCellCount,hp] <;> omega
  have hscale : (Q:ℝ)*α ≤ 4 := by
    have r := hP.2.1
    cases hp : P.paired <;> simp [Q,connectorCellCount,hp] <;> push_cast <;> linarith
  obtain ⟨_,j,_,hεn⟩ := hfault
  change ((F.card+extra+j+(connectorFaultEdges P J).card : ℕ):ℝ) ≤ ε*n at hεn
  have hpn : (p:ℝ) ≤ α^3*n/1024 := by
    dsimp only [p]
    push_cast at hεn ⊢
    linarith only [hεn, mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      hD, Nat.cast_nonneg j (α:=ℝ),Nat.cast_nonneg extra (α:=ℝ)]
  have hU : 0 ≤ α^3*(n:ℝ)/1024 := by positivity
  have huQ : α^3*(n:ℝ)/1024 ≤ Q*(α^3*(n:ℝ)/1024) :=
    le_mul_of_one_le_left hU (show (1:ℝ) ≤ Q by exact_mod_cast hQ)
  have htotal : (p:ℝ)+4*Q*B ≤ 5*Q*(α^3*(n:ℝ)/1024) := by
    linarith only [hpn,huQ,mul_le_mul_of_nonneg_left hB (show (0:ℝ) ≤ 4*Q by positivity)]
  have hmul := mul_le_mul_of_nonneg_left htotal (show (0:ℝ) ≤ 2*(Q:ℝ)^2 by positivity)
  have hcub := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (Q:ℝ)*α) hscale 3
  have hcap := mul_le_mul_of_nonneg_right hcub (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hroom : 2*(Q:ℝ)^2*((p:ℝ)+4*Q*B) < n := by
    have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith only [hmul,hcap,hnR]
  change 2*Q^2*(p+4*Q*B) < n
  exact_mod_cast hroom

/-- A request for t components reserves at most 2t original terminals. -/
theorem request_terminal_count_le {n t : ℕ} (R : Request n t) :
    (Terminals R).toFinset.card ≤ 2*t := by
  have count (f : Option (V n × V n) → List (V n)) (h : ∀ a, (f a).length ≤ 2)
      (l : List (Option (V n × V n))) : (l.flatMap f).length ≤ 2*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have ha := h a
      omega
  have hl : (Terminals R).length ≤ 2*(List.ofFn R.ends).length := by
    unfold Terminals
    apply count
    rintro (_|⟨x,y⟩) <;> simp
  exact (Terminals R).toFinset_card_le.trans (by simpa only [List.length_ofFn] using hl)

end
end DenseVTSpanning
