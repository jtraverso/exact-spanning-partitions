module

public import SL_PairedQuotaBudget
public import SL_ComponentTerminals
public import SL_PairedPlanLoads

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- Quantitative controls of the physical terminal sets realized by one
specific signed connector table, including its proportional row capacities. -/
def PairedRequestVisitLoads {n t : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    (F : Finset (V n)) (R : Request n t) (h : Fin t → Fin P.r → ℤ)
    (z : Fin t → PhysicalConnectorType G P → ℕ) (out : PhysicalConnectorCopies G P z × Bool ↪ V n) : Prop :=
  ∃ cap : Fin t → ℕ,
    (∑ i, cap i) = 2*F.card+1 ∧
    (∀ i, |(cap i:ℝ) - (2*(F.card:ℝ)+1)*R.order i/(n-F.card : ℕ)| < 1) ∧
    (∀ i, (∑ b, |h i b|) ≤ 1+2*(cap i:ℤ)) ∧
    (∑ i, ∑ b, |h i b|) ≤ (t:ℤ)+4*F.card+2 ∧
    (∀ i e, (z i e:ℤ) ≤ 12*(∑ b, |h i b|)+13) ∧
    (∀ i b, ((componentBlockTerminals z out R i b).card:ℤ) ≤
      8*(P.r:ℤ)*(12*(∑ j, |h i j|)+13)+4)

/-- Quantitative row loads and physical quota charges for the same connector copies. -/
theorem paired_physical_terminal_quota_charges_with_loads {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ)) :
    ∃ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n),
      PairedRequestVisitLoads F R h z out ∧
      (∀ b, ∑ i, h i b = blockFaultDefect P F P.side b) ∧
      (∑ i, ∑ b, |h i b|) ≤ (t:ℤ)+4*F.card+2 ∧
      (∀ i, (∑ b, |h i b|)%2 = (R.order i:ℤ)%2 ∧
        2*(∑ b, |h i b|) ≤ (R.order i:ℤ) ∧
        (∀ e, 0 < z i e) ∧
        ∀ b, (∑ e, (z i e:ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
          (physicalConnectorSigns G P) e b) = 2*h i b - requestBlockEnds P R i b) ∧
      (∀ i b, ((componentBlockTerminals z out R i b).card:ℝ)+2 +
        (F.card:ℝ)*R.order i/(∑ j, (R.order j:ℝ)) + 2 ≤ (R.order i:ℝ)/(16*P.r)) ∧
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true)) := by
  obtain ⟨cap,h,z,out,capSum,near,columns,total,row,hout,good⟩ :=
    paired_request_physical_connectors hG hP hp hR hb ha ha1 hε hL
  have outBlock (w) : P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧
      out w ∉ F ∪ (Terminals R).toFinset := ⟨congrArg Prod.fst (hout w).1,(hout w).2⟩
  have count := (component_block_terminals_spec z out hR outBlock).1
  have paid (i : Fin t) (b : Fin P.r) :
      2*(∑ j, |h i j|) ≤ (R.order i:ℤ) ∧
      (((componentBlockTerminals z out R i b).card + 2 : ℕ):ℝ) +
        (F.card:ℝ)*R.order i/(∑ j, (R.order j:ℝ)) + 2 ≤ (R.order i:ℝ)/(16*P.r) ∧
      ((componentBlockTerminals z out R i b).card:ℤ) ≤ 8*(P.r:ℤ)*(12*(∑ j, |h i j|)+13)+4 := by
    let H : ℤ := ∑ j, |h i j|
    let M := (12*H+13).toNat
    have hpos : 0 ≤ 12*H+13 := by
      have h0 : 0 ≤ H := Finset.sum_nonneg (fun j _ => abs_nonneg _)
      omega
    have hM : (M:ℤ) = 12*H+13 := Int.toNat_of_nonneg hpos
    have mult (e) : z i e ≤ M := by
      exact_mod_cast (((row i).2.2.1 e).2.trans_eq hM.symm)
    have loads := physical_block_connector_load (z i) M mult b
    have ends : ordinaryRequestBlockEnds P R i b ≤ 2 := by
      cases he : R.ends i with
      | none => simp [ordinaryRequestBlockEnds,he]
      | some p =>
        obtain ⟨u,v⟩ := p
        simp only [ordinaryRequestBlockEnds,he]
        split_ifs <;> decide
    let T := (componentBlockTerminals z out R i b).card + 2
    have hT : T ≤ 8*P.r*M+4 := by have ec := count i b; dsimp only [T]; omega
    have hTZ : (T:ℤ) ≤ 8*(P.r:ℤ)*(12*H+13)+4 := by rw [← hM]; exact_mod_cast hT
    have margin := paired_request_row_quota_margin hP hR hb ha ha1 hε hL i (cap i) (h i) T
      (near i) (row i).2.1 hTZ
    have cardle : ((componentBlockTerminals z out R i b).card:ℤ) ≤ T := by
      exact_mod_cast (show (componentBlockTerminals z out R i b).card ≤ T by dsimp [T]; omega)
    exact ⟨margin.1,margin.2,cardle.trans hTZ⟩
  have loads : PairedRequestVisitLoads F R h z out :=
    ⟨cap,capSum,near,fun i => (row i).2.1,total,
      fun i e => ((row i).2.2.1 e).2,fun i b => (paid i b).2.2⟩
  refine ⟨h,z,out,loads,columns,total,?_,?_,hout,good⟩
  · intro i
    exact ⟨(row i).1,(paid i ⟨0,hP.1⟩).1,fun e => ((row i).2.2.1 e).1,(row i).2.2.2⟩
  · intro i b
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (paid i b).2.1


/-- In a paired host, simultaneously choose all actual connectors and pay the
row and local terminal charges needed by the quota allocation. Two extra
vertices per row and block are allowed for an auxiliary closing edge. -/
theorem paired_physical_terminal_quota_charges {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ)) :
    ∃ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n),
      (∀ b, ∑ i, h i b = blockFaultDefect P F P.side b) ∧
      (∑ i, ∑ b, |h i b|) ≤ (t:ℤ)+4*F.card+2 ∧
      (∀ i, (∑ b, |h i b|)%2 = (R.order i:ℤ)%2 ∧
        2*(∑ b, |h i b|) ≤ (R.order i:ℤ) ∧
        (∀ e, 0 < z i e) ∧
        ∀ b, (∑ e, (z i e:ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
          (physicalConnectorSigns G P) e b) = 2*h i b - requestBlockEnds P R i b) ∧
      (∀ i b, ((componentBlockTerminals z out R i b).card:ℝ)+2 +
        (F.card:ℝ)*R.order i/(∑ j, (R.order j:ℝ)) + 2 ≤ (R.order i:ℝ)/(16*P.r)) ∧
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true)) := by
  obtain ⟨h,z,out,_,rest⟩ :=
    paired_physical_terminal_quota_charges_with_loads hG hP hp hR hb ha ha1 hε hL
  exact ⟨h,z,out,rest⟩

end
end DenseVTSpanning
