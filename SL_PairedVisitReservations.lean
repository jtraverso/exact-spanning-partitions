module

public import SL_RequestVisitOrders
public import SL_PairedTerminalGroups
public import SL_ResidualReservationBudget

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Fix the same connector copies, visits, and integer quota table before the
matching is chosen. On every physical block, any protected matching of the
two actual fine cells then realizes the split indices and all signed and
balanced singleton slots, leaving precisely the prescribed free orders. -/
theorem paired_visit_physical_reservations {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {F : Finset (V n)} {R : Request n t}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ))
    (paths : ∀ i, R.ends i ≠ none) :
    ∃ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (m : ℕ)
      (s residual : Fin t → Fin P.r → ℕ),
      let T := componentBlockTerminals z out R
      let layer := fun i => Finset.univ.biUnion (T i)
      let D := Finset.univ.biUnion layer
      let splitCount := fun b => (∑ i, (h i b).toNat) - fineFaultCount P F b false
      let spare := fun b => fineFaultCount P F b false + splitCount b - ∑ i, (h i b).toNat
      PairedRequestVisitLoads F R h z out ∧
      (∀ i, PhysicalPathVisitOrder R z out i) ∧ 2*P.r*m = n ∧
      (∀ i e, 0 < z i e) ∧
      (∀ i b, (∑ e, (z i e : ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
        (physicalConnectorSigns G P) e b) = 2*h i b - requestBlockEnds P R i b) ∧
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      (∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true))) ∧
      Disjoint F D ∧ SheetPoolPartition D layer ∧
      (∀ i, 2*((∑ b, s i b) + (∑ b, (T i b).card) + (∑ b, residual i b)) +
        (∑ b, (h i b).toNat) + (∑ b, (-h i b).toNat) = R.order i) ∧
      (∀ i b, (R.order i:ℝ)/(16*(P.r:ℝ)) ≤ (s i b:ℝ)) ∧
      (∀ b, (∑ i, residual i b) = spare b) ∧
      (∀ i b, |(residual i b:ℝ) - (spare b:ℝ)*R.order i/(∑ j, (R.order j:ℝ))| < 1) ∧
      (∀ i b, (residual i b:ℝ) ≤ (F.card:ℝ)*R.order i/(n-F.card : ℕ)+1) ∧
      (∀ b, splitCount b = (∑ i, (-h i b).toNat) - fineFaultCount P F b true ∧
        spare b = fineFaultCount P F b true + splitCount b - ∑ i, (-h i b).toNat) ∧
      ∀ (b : Fin P.r) (I : Type) [Fintype I] [DecidableEq I] (e f : I ↪ V n),
        Finset.univ.map e = Finset.univ.filter (fun v => P.block v=b ∧ P.side v=true) →
        Finset.univ.map f = Finset.univ.filter (fun v => P.block v=b ∧ P.side v=false) →
        (∀ j, ¬ (e j ∈ F ∪ D ∧ f j ∈ F ∪ D)) →
        let split := (∑ i, (h i b).toNat) - fineFaultCount P F b false
        let S := freePairPool e f (F ∪ D)
        ∃ Q : Finset I, Q ⊆ S ∧ Q.card = split ∧ (S \ Q).card = ∑ i, s i b ∧
          Nonempty ((Σ i, Fin ((h i b).toNat) ⊕ Fin (residual i b)) ≃
            ↥(matchedSingletonPool e f F Q)) ∧
          Nonempty ((Σ i, Fin ((-h i b).toNat) ⊕ Fin (residual i b)) ≃
            ↥(matchedSingletonPool f e F Q)) := by
  classical
  letI : Nonempty (Fin t) := ⟨⟨0,hR.1⟩⟩
  obtain ⟨h,z,out,m,loads,ms,hout,good,_,bal,pos,flow,quota⟩ :=
    paired_request_free_quotas_with_loads hG hP hp hR hb ha ha1 hε hL
  obtain ⟨s,res,rem,rounding,splits,col,row,share⟩ :=
    quota (fun _ _ => 0) (fun _ _ => by decide)
  let T := componentBlockTerminals z out R
  let layer := fun i => Finset.univ.biUnion (T i)
  let D := Finset.univ.biUnion layer
  have coords (w) : P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧
      out w ∉ F ∪ (Terminals R).toFinset := ⟨congrArg Prod.fst (hout w).1,(hout w).2⟩
  obtain ⟨avoid,part,counts⟩ := component_matched_terminal_groups z out hR coords
  have tour (i : Fin t) : PhysicalPathVisitOrder R z out i :=
    physical_visit_order_at_virtual R i z out (paths i) (fun w => (coords w).1)
      (request_connector_visit_order hG hP R i (z i) (h i) (pos i) (Or.inr (paths i)) (flow i))
  have nsum : (∑ j, R.order j) = n-F.card := by have := hR.2.2.1; omega
  have realSum : (∑ j, (R.order j:ℝ)) = ((n-F.card:ℕ):ℝ) := by exact_mod_cast nsum
  have resBound (i b) : (res i b:ℝ) ≤ (F.card:ℝ)*R.order i/(n-F.card : ℕ)+1 := by
    let plus := ∑ i, (h i b).toNat
    let fault := fineFaultCount P F b false
    let spare := fault + (plus-fault) - plus
    have small : spare ≤ F.card := by
      have one : spare ≤ fault := by dsimp only [spare]; omega
      exact one.trans (Finset.card_filter_le F _)
    have near := (abs_lt.mp (rounding i b)).2
    change (res i b:ℝ) - (spare:ℝ)*R.order i/(∑ j, (R.order j:ℝ)) < 1 at near
    rw [realSum] at near
    have bound := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small : (spare:ℝ) ≤ F.card)
        (Nat.cast_nonneg (R.order i))) (Nat.cast_nonneg (n-F.card) (α := ℝ))
    linarith only [near,bound]
  refine ⟨h,z,out,m,s,res,loads,tour,ms,pos,flow,hout,good,avoid,part,?_,share,rem,rounding,resBound,splits,?_⟩
  · simpa only [Nat.add_zero] using row
  intro b I _ _ e f left right protect split S
  have dis : Disjoint (Finset.univ.map e) (Finset.univ.map f) := by
    rw [left,right]
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact Bool.noConfusion (((Finset.mem_filter.mp hv).2.2).symm.trans (Finset.mem_filter.mp hw).2.2)
  have cover : (Finset.univ.map e) ∪ (Finset.univ.map f) =
      Finset.univ.filter (fun v => P.block v=b) := by
    rw [left,right]
    ext v
    cases hx : P.side v <;> simp [hx]
  have fault (y : I ↪ V n) (a : Bool)
      (image : Finset.univ.map y = Finset.univ.filter (fun v => P.block v=b ∧ P.side v=a)) :
      ((Finset.univ.map y) ∩ F).card = fineFaultCount P F b a := by
    rw [image,fineFaultCount]
    congr 1
    ext v
    simp only [Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have fA := fault e true left
  have fB := fault f false right
  have two : Fintype.card I+Fintype.card I = (Finset.univ.filter (fun v => P.block v=b)).card := by
    simpa only [cover,Finset.card_map,Finset.card_univ] using (Finset.card_union_of_disjoint dis).symm
  have cm : m = Fintype.card I := by
    apply Nat.eq_of_mul_eq_mul_left (by have := hP.1; omega : 0 < 2*P.r)
    calc
      2*P.r*m = n := ms
      _ = P.r*(Finset.univ.filter (fun v => P.block v=b)).card := (physical_block_order P hG hP b).symm
      _ = 2*P.r*(Fintype.card I) := by rw [← two]; ring
  have terms (i : Fin t) : (matchedTerminalPairs e f (layer i)).card = (T i b).card :=
    counts b I e f dis cover protect i
  have slots := realize_router_reservations e f F D avoid protect layer part.1 part.2
    (fun i => (h i b).toNat) (fun i => (-h i b).toNat) (fun i => res i b) (fun i => s i b)
    (by simpa only [fA,fB] using bal b)
    (by simpa only [fB] using rem b)
    (by simpa only [fA,fB,terms,Nat.add_zero,← cm] using col b)
  simpa only [fB] using slots

end
end DenseVTSpanning
