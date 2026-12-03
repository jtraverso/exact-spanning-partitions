module

public import SL_PairedRequestCharges
public import SL_PairedQuotaColumns
public import SL_PairedFreeOrders
public import SL_PhysicalSheetScale

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- Physical quota witnesses together with their local and total load bounds. -/
theorem paired_request_free_quotas_with_loads {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ)) :
    ∃ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (m : ℕ),
      PairedRequestVisitLoads F R h z out ∧
      2*P.r*m = n ∧
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      (∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true))) ∧
      (∀ b, ∑ i, h i b = blockFaultDefect P F P.side b) ∧
      (∀ b, (∑ i, (h i b).toNat) + fineFaultCount P F b true =
        (∑ i, (-h i b).toNat) + fineFaultCount P F b false) ∧
      (∀ i e, 0 < z i e) ∧
      (∀ i b, (∑ e, (z i e:ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
        (physicalConnectorSigns G P) e b) = 2*h i b - requestBlockEnds P R i b) ∧
      ∀ (closing : Fin t → Fin P.r → ℕ), (∀ i b, closing i b ≤ 2) →
      let p := fun i b => (h i b).toNat
      let q := fun i b => (-h i b).toNat
      let a := fun b => fineFaultCount P F b true
      let d := fun b => fineFaultCount P F b false
      let T := fun i b => (componentBlockTerminals z out R i b).card + closing i b
      let split := fun b => (∑ i, p i b) - d b
      let rem := fun b => d b + split b - ∑ i, p i b
      ∃ s residual : Fin t → Fin P.r → ℕ,
        (∀ b, (∑ i, residual i b) = rem b) ∧
        (∀ i b, |(residual i b:ℝ) - (rem b:ℝ)*(R.order i:ℝ)/(∑ j, (R.order j:ℝ))| < 1) ∧
        (∀ b, split b = (∑ i, q i b)-a b ∧ rem b = a b + split b - ∑ i, q i b) ∧
        (∀ b, (∑ i, s i b) + a b + d b + (∑ i, T i b) + split b = m) ∧
        (∀ i, 2*((∑ b, s i b) + (∑ b, T i b) + (∑ b, residual i b)) +
           (∑ b, p i b) + (∑ b, q i b) = R.order i) ∧
        ∀ i b, (R.order i:ℝ)/(16*(P.r:ℝ)) ≤ (s i b:ℝ) := by
  obtain ⟨h,z,out,loads,col,total,row,pay,hout,good⟩ :=
    paired_physical_terminal_quota_charges_with_loads hG hP hp hR hb ha ha1 hε hL
  obtain ⟨v,hv⟩ := hP.2.2.1 ⟨0,hP.1⟩
  obtain ⟨k,hk,_,hdeg⟩ := hP.2.2.2.2.2.1
  let m := (physicalSheet P (v,false) true).card
  have size : 2*P.r*m = n := by
    simpa [m,hp] using (physical_sheet_orders P hG hP hk hdeg (v,false))
  have npos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have mpos : 0 < m := by
    by_contra! bad
    have h0 : m = 0 := Nat.eq_zero_of_le_zero bad
    rw [h0,Nat.mul_zero] at size
    omega
  letI : Nonempty (Fin P.r) := ⟨⟨0,hP.1⟩⟩
  have cap := paired_request_column_capacity hP hp hR hb ha ha1 hε hL size
  obtain ⟨par,localSize,balance,columnSize⟩ := paired_signed_quota_margins P F R.order h
    col total (fun i => (row i).1) (fun i => (row i).2.1) cap
  refine ⟨h,z,out,m,loads,size,hout,good,col,?_,fun i => (row i).2.2.1,fun i => (row i).2.2.2,?_⟩
  · intro b
    exact (Nat.add_comm _ _).trans ((balance b).trans (Nat.add_comm _ _))
  intro closing close p q a d T split rem
  have tot : (∑ i, R.order i) + (∑ b, a b) + (∑ b, d b) =
      2*(Fintype.card (Fin P.r)*m) := by
    have sumFault := (fine_fault_count_spec P F).1
    have sumOrd := hR.2.2.1
    calc
      _ = (∑ i, R.order i) + F.card := by
        rw [Nat.add_assoc]
        exact congrArg (fun k => (∑ i, R.order i) + k) sumFault
      _ = n := sumOrd
      _ = _ := by simpa only [Fintype.card_fin,Nat.mul_assoc] using size.symm
  have charge (i b) : (T i b:ℝ) + ((min (a b) (d b):ℕ):ℝ)*(R.order i:ℝ)/
      (∑ j, (R.order j:ℝ)) + 2 ≤ (R.order i:ℝ)/(16*(Fintype.card (Fin P.r):ℝ)) := by
    have hmin : min (a b) (d b) ≤ F.card := (min_le_left _ _).trans (Finset.card_filter_le F _)
    have frac := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmin : ((min (a b) (d b):ℕ):ℝ) ≤ F.card)
        (Nat.cast_nonneg (R.order i) (α:=ℝ))) (show 0 ≤ ∑ j, (R.order j:ℝ) by positivity)
    have c : (closing i b:ℝ) ≤ 2 := by exact_mod_cast close i b
    dsimp only [T]
    rw [Nat.cast_add,Fintype.card_fin]
    linarith only [pay i b,frac,c]
  have orders := paired_free_orders R.order p q T a d m mpos tot par localSize balance columnSize charge
  simpa only [Fintype.card_fin] using orders


/-- The physical connectors selected for an arbitrary compatible paired
request support an exact integer quota table. The same selected connectors
work for every choice of up to two additional closing terminals in each
cell. The signed singletons, residual balanced pairs, split pairs and intact
sample orders use the two actual fault counts of each physical block. -/
theorem paired_request_free_quotas {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ)) :
    ∃ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (m : ℕ),
      2*P.r*m = n ∧
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      (∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true))) ∧
      (∀ b, ∑ i, h i b = blockFaultDefect P F P.side b) ∧
      (∀ b, (∑ i, (h i b).toNat) + fineFaultCount P F b true =
        (∑ i, (-h i b).toNat) + fineFaultCount P F b false) ∧
      (∀ i e, 0 < z i e) ∧
      (∀ i b, (∑ e, (z i e:ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
        (physicalConnectorSigns G P) e b) = 2*h i b - requestBlockEnds P R i b) ∧
      ∀ (closing : Fin t → Fin P.r → ℕ), (∀ i b, closing i b ≤ 2) →
      let p := fun i b => (h i b).toNat
      let q := fun i b => (-h i b).toNat
      let a := fun b => fineFaultCount P F b true
      let d := fun b => fineFaultCount P F b false
      let T := fun i b => (componentBlockTerminals z out R i b).card + closing i b
      let split := fun b => (∑ i, p i b) - d b
      let rem := fun b => d b + split b - ∑ i, p i b
      ∃ s residual : Fin t → Fin P.r → ℕ,
        (∀ b, (∑ i, residual i b) = rem b) ∧
        (∀ i b, |(residual i b:ℝ) - (rem b:ℝ)*(R.order i:ℝ)/(∑ j, (R.order j:ℝ))| < 1) ∧
        (∀ b, split b = (∑ i, q i b)-a b ∧ rem b = a b + split b - ∑ i, q i b) ∧
        (∀ b, (∑ i, s i b) + a b + d b + (∑ i, T i b) + split b = m) ∧
        (∀ i, 2*((∑ b, s i b) + (∑ b, T i b) + (∑ b, residual i b)) +
           (∑ b, p i b) + (∑ b, q i b) = R.order i) ∧
        ∀ i b, (R.order i:ℝ)/(16*(P.r:ℝ)) ≤ (s i b:ℝ) := by
  obtain ⟨h,z,out,m,_,rest⟩ :=
    paired_request_free_quotas_with_loads hG hP hp hR hb ha ha1 hε hL
  exact ⟨h,z,out,m,rest⟩

end
end DenseVTSpanning
