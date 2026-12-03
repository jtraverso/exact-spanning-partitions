module

public import SL_PairedVisitReservations
public import SL_SplitRouterLayers

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Choose the lift whose physical false sheet is the true fine cell. This
fixes the sign convention for the singleton quotas on both projections. -/
theorem paired_visit_oriented_sheets {n : ℕ} (P : Partition n) (hp : P.paired = true)
    (u : V n) (b : Fin P.r) (hu : P.block u = b) (s : Bool) :
    physicalSheet P (u,!P.side u) s = Finset.univ.filter (fun v => P.block v=b ∧ P.side v=(!s)) := by
  ext v
  cases hs : P.side u <;> cases hv : P.side v <;> cases s <;>
    simp [physicalSheet,SameLift,hp,hu,hs,hv] <;> exact eq_comm

/-- With its base vertex on the matching sheet, the alternative lift has
the false/true fine labels in their original order. -/
theorem paired_visit_aligned_sheets {n : ℕ} (P : Partition n) (hp : P.paired = true)
    (u : V n) (b : Fin P.r) (hu : P.block u = b) (s : Bool) :
    physicalSheet P (u,P.side u) s = Finset.univ.filter (fun v => P.block v=b ∧ P.side v=s) := by
  ext v
  cases hs : P.side u <;> cases hv : P.side v <;> cases s <;>
    simp [physicalSheet,SameLift,hp,hu,hs,hv] <;> exact eq_comm

/-- Construct the protected physical matching at the actual block charge.
Every prescribed split with its quota-table size leaves an intact pool
whose missing-index cost is small enough for narrow simultaneous sampling. -/
theorem paired_visit_protected_matching {n t d k L : ℕ} {ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {F : Finset (V n)} {R : Request n t}
    (hR : Compatible G F L R) (hp : P.paired = true) (hcut : StrongCoverCuts G P d)
    (hkd : k ≤ d) (hk : 0 < k) (hd : ∀ v, CoreDegree G P v = k) (budget : Budget ε P G F J 0)
    (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
    (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (loads : PairedRequestVisitLoads F R h z out)
    (coords : ∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
      out w ∉ F ∪ (Terminals R).toFinset)
    (u : V n) (b : Fin P.r) (hu : P.block u = b) :
    let v : V n × Bool := (u,!P.side u)
    let A := physicalSheet P v false
    let B := physicalSheet P v true
    let m := B.card
    let x := (k:ℝ)/m
    let c := ε*n-(F.card:ℝ)
    let T := componentBlockTerminals z out R
    let D := Finset.univ.biUnion (fun i => Finset.univ.biUnion (T i))
    let q := (∑ i, (h i b).toNat) - fineFaultCount P F b false
    2*(∑ i, ((T i b).card:ℝ)) + 2*F.card + ((t:ℝ)+4*F.card+2) + c+1 ≤ x^2*m/10^12 →
    0 < x ∧ x ≤ 1 ∧ physicalSheet P (u,P.side u) false = B ∧
      physicalSheet P (u,P.side u) true = A ∧
    ∃ μ : ↥A ≃ ↥B,
      let e := sheetInclusion A
      let f := matchedProjection μ
      let S := freePairPool e f (F ∪ D)
      Finset.univ.map e = Finset.univ.filter (fun w => P.block w=b ∧ P.side w=true) ∧
      Finset.univ.map f = Finset.univ.filter (fun w => P.block w=b ∧ P.side w=false) ∧
      (∀ j, G.Adj (e j) (f j) ∧ ¬ J.Adj (e j) (f j) ∧ ¬ (e j ∈ F ∪ D ∧ f j ∈ F ∪ D)) ∧
      ∀ Q : Finset ↥A, Q ⊆ S → Q.card = q →
        ((m-(S \ Q).card:ℕ):ℝ)+c+1 ≤ x^2*m/10^12 := by
  classical
  intro v A B m x c T D q agg
  have Aeq : A = Finset.univ.filter (fun w => P.block w=b ∧ P.side w=true) :=
    paired_visit_oriented_sheets P hp u b hu false
  have Beq : B = Finset.univ.filter (fun w => P.block w=b ∧ P.side w=false) :=
    paired_visit_oriented_sheets P hp u b hu true
  have outBlock (w) : P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧
      out w ∉ F ∪ (Terminals R).toFinset := ⟨congrArg Prod.fst (coords w).1,(coords w).2⟩
  obtain ⟨_,loc,_⟩ := component_block_terminals_spec z out hR outBlock
  let U := Finset.univ.biUnion (fun i => T i b)
  have hit {w : V n} (hw : w ∈ D) (hwb : P.block w=b) : w ∈ U := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    have eq : j=b := ((loc i j w hj).1).symm.trans hwb
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,eq ▸ hj⟩
  have charge (W : Finset (V n)) (hw : ∀ w ∈ W, P.block w=b) :
      (W ∩ (F ∪ D)).card ≤ F.card + ∑ i, (T i b).card := by
    have sub : W ∩ (F ∪ D) ⊆ F ∪ U := by
      intro w hh
      obtain ⟨hW,hFD⟩ := Finset.mem_inter.mp hh
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hFD).imp id (fun hh => hit hh (hw w hW)))
    exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _)
  have left := charge A (fun w hw => (Finset.mem_filter.mp (Aeq ▸ hw)).2.1)
  have right := charge B (fun w hw => (Finset.mem_filter.mp (Beq ▸ hw)).2.1)
  obtain ⟨_,_,_,_,total,_,_⟩ := loads
  have row (i) : ((h i b).toNat:ℤ) ≤ ∑ j, |h i j| := by
    have one : ((h i b).toNat:ℤ) ≤ |h i b| := by
      by_cases hpos : 0 ≤ h i b
      · rw [abs_of_nonneg hpos]; omega
      · rw [abs_of_neg (lt_of_not_ge hpos)]; omega
    exact one.trans (Finset.single_le_sum (fun j _ => abs_nonneg (h i j)) (Finset.mem_univ b))
  have plus : ((∑ i, (h i b).toNat : ℕ):ℤ) ≤ (t:ℤ)+4*F.card+2 := by
    exact_mod_cast (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)).trans total
  have qZ : (q:ℤ) ≤ (t:ℤ)+4*F.card+2 := by
    apply le_trans _ plus
    exact_mod_cast (Nat.sub_le (∑ i, (h i b).toNat) (fineFaultCount P F b false))
  have qR : (q:ℝ) ≤ (t:ℝ)+4*F.card+2 := by exact_mod_cast qZ
  let p := (A ∩ (F ∪ D)).card+(B ∩ (F ∪ D)).card
  have pR : (p:ℝ) ≤ 2*(∑ i, ((T i b).card:ℝ))+2*F.card := by
    exact_mod_cast (show p ≤ 2*(∑ i, (T i b).card)+2*F.card by dsimp [p]; omega)
  have loss : ((p+q:ℕ):ℝ)+c+1 ≤ x^2*m/10^12 := by
    push_cast
    linarith only [agg,pR,qR]
  obtain ⟨μ,hμ⟩ := protected_matching_at_router_budget hcut hkd hk hd budget v q (D := D) (by
    change ((p+q:ℕ):ℝ)+(ε*n-((F.card+0:ℕ):ℝ))+1 ≤ x^2*m/100000000
    simp only [Nat.add_zero]
    change ((p+q:ℕ):ℝ)+c+1 ≤ x^2*m/100000000
    linarith only [loss,mul_nonneg (sq_nonneg x) (Nat.cast_nonneg m (α:=ℝ))])
  have km : k ≤ m := (physical_sheet_core_rectangles hcut hkd hk hd v).1
  have mpos : (0:ℝ) < m := Nat.cast_pos.mpr (hk.trans_le km)
  refine ⟨div_pos (Nat.cast_pos.mpr hk) mpos,(div_le_one mpos).mpr (Nat.cast_le.mpr km),
    (paired_visit_aligned_sheets P hp u b hu false).trans Beq.symm,
    (paired_visit_aligned_sheets P hp u b hu true).trans Aeq.symm,?_⟩
  let e := sheetInclusion A
  let f := matchedProjection μ
  let S := freePairPool e f (F ∪ D)
  obtain ⟨coverA,coverB⟩ := matching_projections_cover μ
  refine ⟨μ,coverA.trans Aeq,coverB.trans Beq,hμ,?_⟩
  intro Q hQ hq
  have ht := freePairPool_protected_count e f (F ∪ D) (fun j => (hμ j).2.2)
  change S.card+((Finset.univ.map e) ∩ (F ∪ D)).card+((Finset.univ.map f) ∩ (F ∪ D)).card =
    Fintype.card ↥A at ht
  have hA : Finset.univ.map e = A := coverA
  have hB : Finset.univ.map f = B := coverB
  have bal : A.card = m := physical_sheet_card_eq P hk hd v
  rw [hA,hB,Fintype.card_coe,bal] at ht
  change Q ⊆ S at hQ
  change Q.card = q at hq
  have subcost : (S \ Q).card + Q.card = S.card := Finset.card_sdiff_add_card_eq_card hQ
  rw [hq] at subcost
  have kept : S.card + p = m := by simpa only [p,Nat.add_assoc] using ht
  have sum : (S \ Q).card + (p+q) = m := by
    calc
      _ = ((S \ Q).card + q) + p := by omega
      _ = S.card + p := by rw [subcost]
      _ = m := kept
  have missed : m-(S \ Q).card = p+q := by omega
  change ((m-(S \ Q).card:ℕ):ℝ)+c+1 ≤ x^2*m/10^12
  rw [missed]
  exact loss

end
end DenseVTSpanning
