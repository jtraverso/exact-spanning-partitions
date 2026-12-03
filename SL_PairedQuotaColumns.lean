module

public import SL_PairedRequestConnectors

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- Fault count on the specified physical fine side of a block. -/
def fineFaultCount {n : ℕ} (P : Partition n) (F : Finset (V n)) (b : Fin P.r) (s : Bool) : ℕ :=
  (F.filter (fun v => P.block v = b ∧ P.side v = s)).card

/-- Count faults across all blocks and express the existing signed defect
using the two physical fine-side counts. -/
theorem fine_fault_count_spec {n : ℕ} (P : Partition n) (F : Finset (V n)) :
    (∑ b, fineFaultCount P F b true) + (∑ b, fineFaultCount P F b false) = F.card ∧
    ∀ b, blockFaultDefect P F P.side b =
      (fineFaultCount P F b false:ℤ) - fineFaultCount P F b true := by
  have split (b : Fin P.r) : fineFaultCount P F b true + fineFaultCount P F b false =
      (F.filter (fun v => P.block v = b)).card := by
    let A := F.filter (fun v => P.block v = b ∧ P.side v = true)
    let B := F.filter (fun v => P.block v = b ∧ P.side v = false)
    have d : Disjoint A B := Finset.disjoint_left.mpr (fun v hv hw => by
      have h1 := (Finset.mem_filter.mp hv).2.2
      have h2 := (Finset.mem_filter.mp hw).2.2
      exact Bool.noConfusion (h1.symm.trans h2))
    have u : A ∪ B = F.filter (fun v => P.block v = b) := by
      ext v
      cases h : P.side v <;> simp [A,B,h]
    change A.card+B.card = _
    rw [← Finset.card_union_of_disjoint d,u]
  have maps : (F : Set (V n)).MapsTo P.block (Finset.univ : Finset (Fin P.r)) :=
    fun _ _ => Finset.mem_univ _
  constructor
  · rw [← Finset.sum_add_distrib]
    simp_rw [split]
    exact (Finset.card_eq_sum_card_fiberwise maps).symm
  · intro b
    have point (u : V n) :
        (if P.block u=b then -Sign (P.side u) else 0) =
        (if P.block u=b ∧ P.side u=false then (1:ℤ) else 0) -
        (if P.block u=b ∧ P.side u=true then (1:ℤ) else 0) := by
      by_cases hb : P.block u=b <;> cases hs : P.side u <;> simp [hb,hs,Sign]
    simp only [blockFaultDefect,point,Finset.sum_sub_distrib]
    simp [fineFaultCount]

/-- The orbit avoidance inequality that selected the connector copies also
pays the total damage in every half-block, whose physical order is m. -/
theorem paired_request_column_capacity {n t L extra m : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hP : Admissible α G P) (hp : P.paired = true) (hR : Compatible G F L R)
    (hb : Budget ε P G F J extra) (ha : 0 < α) (ha1 : α ≤ 1)
    (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ))
    (hm : 2*P.r*m = n) : 2*(t+5*F.card+2) ≤ m := by
  let c := 2*P.r
  let K := 25*t+48*F.card+24
  let U := F.card+(Terminals R).toFinset.card+(connectorFaultEdges P J).card+4*c*K
  have cp : 0 < c := by dsimp [c]; have := hP.1; omega
  have hk : 2*(t+5*F.card+2) ≤ K := by dsimp only [K]; omega
  have hKU : K ≤ U := by
    have e := Nat.mul_le_mul_right K (show 1 ≤ 4*c by omega)
    dsimp only [U]
    omega
  have hc : c ≤ 2*c^2 := by nlinarith only [Nat.mul_le_mul_left c (show 1 ≤ c by omega)]
  have room := paired_request_connector_room hP hp hR hb ha ha1 hε hL
  simp only [connectorCellCount,hp,if_true] at room
  change 2*c^2*U < n at room
  have bound : c*(2*(t+5*F.card+2)) ≤ c*m := calc
    c*(2*(t+5*F.card+2)) ≤ (2*c^2)*U := Nat.mul_le_mul hc (hk.trans hKU)
    _ ≤ n := room.le
    _ = c*m := hm.symm
  exact Nat.le_of_mul_le_mul_left bound cp

/-- The signed output of the connector flow satisfies the integer parity,
row, column-balance, and column-capacity hypotheses of paired_free_orders,
using the actual numbers of faults on its two sides. -/
theorem paired_signed_quota_margins {n t m : ℕ} (P : Partition n) (F : Finset (V n))
    (ell : Fin t → ℕ) (h : Fin t → Fin P.r → ℤ)
    (col : ∀ b, ∑ i, h i b = blockFaultDefect P F P.side b)
    (total : (∑ i, ∑ b, |h i b|) ≤ (t:ℤ)+4*F.card+2)
    (par : ∀ i, (∑ b, |h i b|)%2 = (ell i:ℤ)%2)
    (row : ∀ i, 2*(∑ b, |h i b|) ≤ (ell i:ℤ))
    (capacity : 2*(t+5*F.card+2) ≤ m) :
    let plus := fun i b => (h i b).toNat
    let minus := fun i b => (-h i b).toNat
    (∀ i, ell i % 2 = ((∑ b, plus i b) + (∑ b, minus i b)) % 2) ∧
    (∀ i, 2*((∑ b, plus i b) + (∑ b, minus i b)) ≤ ell i) ∧
    (∀ b, fineFaultCount P F b true + (∑ i, plus i b) =
      fineFaultCount P F b false + (∑ i, minus i b)) ∧
    ∀ b, 2*(fineFaultCount P F b true + (∑ i, plus i b)) ≤ m := by
  intro plus minus
  have decomp (i b) : (plus i b:ℤ) - minus i b = h i b ∧
      (plus i b:ℤ) + minus i b = |h i b| := by
    dsimp only [plus,minus]
    by_cases h0 : 0 ≤ h i b
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg (lt_of_not_ge h0)]; omega
  have norm (i) : (((∑ b, plus i b) + (∑ b, minus i b) : ℕ):ℤ) = ∑ b, |h i b| := by
    simp only [Nat.cast_add,Nat.cast_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => (decomp i b).2)
  have diff (b) : ((∑ i, plus i b:ℕ):ℤ) - ((∑ i, minus i b:ℕ):ℤ) =
      (fineFaultCount P F b false:ℤ) - fineFaultCount P F b true := by
    rw [← (fine_fault_count_spec P F).2 b,← col b]
    simp only [Nat.cast_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (decomp i b).1)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi := norm i
    have hp := par i
    omega
  · intro i
    have hi := norm i
    have hr := row i
    omega
  · intro b
    have hd := diff b
    omega
  · intro b
    have le (i : Fin t) : (plus i b:ℤ) ≤ ∑ j, |h i j| := by
      have cell := Finset.single_le_sum (fun j _ => abs_nonneg (h i j)) (Finset.mem_univ b)
      have he := (decomp i b).2
      have hn : 0 ≤ (minus i b:ℤ) := Nat.cast_nonneg _
      linarith only [cell,he,hn]
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => le i)
    have hcast : ((∑ i, plus i b:ℕ):ℤ) ≤ (t:ℤ)+4*F.card+2 := by
      simpa only [Nat.cast_sum] using s.trans total
    have fSub : fineFaultCount P F b true ≤ F.card := Finset.card_filter_le _ _
    omega

end
end DenseVTSpanning
