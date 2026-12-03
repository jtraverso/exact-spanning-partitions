module

public import SL_PairedVisitAssembly
public import SL_ResidualSheetAssembly

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Output on one coarse paired block. A and B are the final false and true
sheets of each component; S and T are their intact free samples. -/
structure PairedBlockVisitData {n t : ℕ} (G J : SimpleGraph (V n)) (P : Partition n)
    (F : Finset (V n)) (R : Request n t) (h : Fin t → Fin P.r → ℤ)
    (z : Fin t → PhysicalConnectorType G P → ℕ) (out : PhysicalConnectorCopies G P z × Bool ↪ V n)
    (s residual : Fin t → Fin P.r → ℕ) (H : ℝ) (b : Fin P.r) where
  A : Fin t → Finset (V n)
  B : Fin t → Finset (V n)
  S : Fin t → Finset (V n)
  T : Fin t → Finset (V n)
  x : ℝ
  δ : ℝ
  leftPart : SheetPoolPartition ((Finset.univ.filter (fun v => P.block v = b ∧ P.side v = false)) \ F) A
  rightPart : SheetPoolPartition ((Finset.univ.filter (fun v => P.block v = b ∧ P.side v = true)) \ F) B
  leftCard : ∀ i, (A i).card = s i b + (componentBlockTerminals z out R i b).card +
    residual i b + (-h i b).toNat
  rightCard : ∀ i, (B i).card = s i b + (componentBlockTerminals z out R i b).card +
    residual i b + (h i b).toNat
  sampleCard : ∀ i, (S i).card = s i b
  terminals : ∀ i, componentBlockTerminals z out R i b ⊆ A i ∪ B i
  fresh : ∀ i, Disjoint (componentBlockTerminals z out R i b) (S i ∪ T i)
  contain : ∀ i, S i ⊆ A i ∧ T i ⊆ B i
  scale : 0 < x ∧ x ≤ 1 ∧ x/2 ≤ δ ∧ δ ≤ x
  linkSize : ∀ i, H ≤ x^6*s i b
  anchorSize : ∀ i, ((A i).card:ℝ) ≤ (1+narrowSampleGain x/8)*s i b
  rectangle : ∀ i, TwoSidedRectangle (survivingRectangleRelation G.Adj J.Adj (fun _ => none))
    (S i) (T i) (narrowSampleGain x) (narrowSampleMass x) (narrowSampleWindow x)
  leftDegrees : ∀ i u, u ∈ A i → neighborCountRange (T i)
    (survivingRectangleRelation G.Adj J.Adj (fun _ => none) u) δ 2
  rightDegrees : ∀ i v, v ∈ B i → neighborCountRange (S i)
    (fun u => survivingRectangleRelation G.Adj J.Adj (fun _ => none) u v) δ 2
  visitSize : ∀ i, ((componentBlockTerminals z out R i b).card:ℝ) ≤ (narrowSampleGain x/2)^2*s i b/128

/-- A full family of physical block constructions on the same allocated visits
suffices for the frozen partition. Exact signed differences and row totals come
from the two sheet cardinalities and the global quota equation. -/
theorem physicalPartition_of_paired_block_data : ∃ H : ℝ, 0 < H ∧
    ∀ {n t L : ℕ} {G J : SimpleGraph (V n)} {P : Partition n} {F : Finset (V n)}
      {R : Request n t} {α : ℝ}, Host α G → Admissible α G P → P.paired = true →
      Compatible G F L R → 2 ≤ L →
      ∀ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
        (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (s residual : Fin t → Fin P.r → ℕ),
      (∀ i e, 0 < z i e) →
      (∀ i b, (∑ e, (z i e:ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
        (physicalConnectorSigns G P) e b) = 2*h i b - requestBlockEnds P R i b) →
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) →
      (∀ j, GoodEdge G J F (out (j,false)) (out (j,true))) →
      (∀ i, PhysicalPathVisitOrder R z out i) →
      (∀ i, 2*((∑ b, s i b) + (∑ b, (componentBlockTerminals z out R i b).card) +
        (∑ b, residual i b)) + (∑ b, (h i b).toNat) + (∑ b, (-h i b).toNat) = R.order i) →
      (∀ b, Nonempty (PairedBlockVisitData G J P F R h z out s residual H b)) → PhysicalPartition G J F R := by
  obtain ⟨H,hH,join⟩ := physicalPartition_of_paired_visit_samples
  refine ⟨H,hH,?_⟩
  intro n t L G J P F R α host adm hp hR hL h z out s residual pos flow coords good orders row blocks
  classical
  let data (b : Fin P.r) := Classical.choice (blocks b)
  let A (i : Fin t) (b : Fin P.r) := (data b).A i
  let B (i : Fin t) (b : Fin P.r) := (data b).B i
  have left (i b v) (hv : v ∈ A i b) : P.block v = b ∧ P.side v = false :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp ((data b).leftPart.1 i hv)).1).2
  have right (i b v) (hv : v ∈ B i b) : P.block v = b ∧ P.side v = true :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp ((data b).rightPart.1 i hv)).1).2
  have cross (i j b) : Disjoint (A i b) (B j b) := Finset.disjoint_left.mpr
    (fun v hv hw => Bool.noConfusion ((left i b v hv).2.symm.trans (right j b v hw).2))
  have separate (i j : Fin t) (hne : i ≠ j) (b : Fin P.r) :
      Disjoint (A i b ∪ B i b) (A j b ∪ B j b) := by
    apply Finset.disjoint_left.mpr
    intro v hi hj
    rcases Finset.mem_union.mp hi with ha|ha <;> rcases Finset.mem_union.mp hj with hb|hb
    · obtain ⟨_,_,unique⟩ := (data b).leftPart.2 v ((data b).leftPart.1 i ha)
      exact hne ((unique i ha).trans (unique j hb).symm)
    · exact Finset.disjoint_left.mp (cross i j b) ha hb
    · exact Finset.disjoint_left.mp (cross j i b) hb ha
    · obtain ⟨_,_,unique⟩ := (data b).rightPart.2 v ((data b).rightPart.1 i ha)
      exact hne ((unique i ha).trans (unique j hb).symm)
  have clean (i b) : Disjoint (A i b ∪ B i b) F := by
    apply Finset.disjoint_left.mpr
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact (Finset.mem_sdiff.mp ((data b).leftPart.1 i h)).2
    · exact (Finset.mem_sdiff.mp ((data b).rightPart.1 i h)).2
  have cell (i b) : (A i b ∪ B i b).card =
      2*(s i b + (componentBlockTerminals z out R i b).card + residual i b) +
        (h i b).toNat + (-h i b).toNat := by
    rw [Finset.card_union_of_disjoint (cross i i b)]
    have aa := (data b).leftCard i
    have bb := (data b).rightCard i
    change (A i b).card = _ at aa
    change (B i b).card = _ at bb
    omega
  have rowSum (i) : (∑ b, (A i b ∪ B i b).card) = R.order i := by
    rw [← row i]
    simp only [cell,Finset.sum_add_distrib,← Finset.mul_sum]
  have balance (i b) : ((B i b).card:ℤ) - ((A i b).card:ℤ) = h i b := by
    have aa := (data b).leftCard i
    have bb := (data b).rightCard i
    change (A i b).card = _ at aa
    change (B i b).card = _ at bb
    omega
  apply join host adm hp hR hL h z out pos flow coords good orders A B
    (fun i b => (data b).S i) (fun i b => (data b).T i) (fun b => (data b).x) (fun b => (data b).δ)
    left right separate clean rowSum balance (fun i b => (data b).terminals i)
    (fun i b => (data b).fresh i) (fun i b => (data b).contain i) (fun b => (data b).scale)
  · intro i b
    rw [(data b).sampleCard i]
    exact (data b).linkSize i
  · intro i b
    rw [(data b).sampleCard i]
    exact (data b).anchorSize i
  · exact fun i b => (data b).rectangle i
  · exact fun i b => (data b).leftDegrees i
  · exact fun i b => (data b).rightDegrees i
  · intro i b
    rw [(data b).sampleCard i]
    exact (data b).visitSize i

end
end DenseVTSpanning
