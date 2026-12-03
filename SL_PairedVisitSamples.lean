module

public import SL_NarrowLayerSampling
public import SL_SampledIndexLinkage
public import SL_ResidualSheetAssembly
public import SL_MatchedSheetConstruction

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- On one sheet the anchors are precisely the terminal-incident pairs and the
singleton slots. They survive; any original terminal on this sheet is included. -/
theorem paired_sheet_anchor_locations {V I K : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (e f : I ↪ V) (F D : Finset V) (Q : Finset I)
    (fd : Disjoint F D) (protect : ∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D))
    (sub : Q ⊆ freePairPool e f (F ∪ D)) (layer : K → Finset V)
    (owner : SheetPoolPartition D layer) (extra residual : K → ℕ)
    (E : (Σ j, Fin (extra j) ⊕ Fin (residual j)) ≃ ↥(matchedSingletonPool e f F Q)) (j : K) :
    let anchor := (matchedTerminalPairs e f (layer j)).map e ∪ sheetSlotGroup E j
    anchor ⊆ (Finset.univ.map e) \ F ∧
      (layer j) ∩ (Finset.univ.map e) ⊆ anchor ∧
      anchor.card ≤ (matchedTerminalPairs e f (layer j)).card + extra j + residual j := by
  intro anchor
  refine ⟨?_,?_,?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with ht|hs
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ht
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,
        ((matchedTerminalPairs_spec e f F D fd protect (layer j) (owner.1 j)).2 i hi).1⟩
    · obtain ⟨z,_,eq⟩ := Finset.mem_map.mp hs
      have hit : v ∈ matchedSingletonPool e f F Q := eq ▸ (E ⟨j,z⟩).property
      obtain ⟨i,he,_⟩ := ((matchedSingletonPool_spec e f F D Q protect sub).2.2 v).mp hit
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩,fun hf =>
        Finset.disjoint_left.mp (matchedSingletonPool_spec e f F D Q protect sub).2.1 hit
          (Finset.mem_union_left _ hf)⟩
  · intro v hv
    obtain ⟨hl,hm⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hm
    apply Finset.mem_union_left
    exact Finset.mem_map.mpr ⟨i,Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,eq.symm ▸ hl⟩),eq⟩
  · simpa only [anchor,sheetSlotGroup,Finset.card_map,Finset.card_univ,Fintype.card_sum,
      Fintype.card_fin,Nat.add_assoc] using
      Finset.card_union_le ((matchedTerminalPairs e f (layer j)).map e) (sheetSlotGroup E j)

/-- Simultaneously sample a matched subpool with possibly unequal fixed anchor
lists on its two sheets. Each unused side of an anchor label is padded with a
surviving endpoint of the same intact subpool. -/
theorem paired_free_anchor_samples (C : ℝ) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧ ∀ {n d k : ℕ} {G J : SimpleGraph (V n)} {P : Partition n}
      {F : Finset (V n)} {extra : ℕ} {ε : ℝ} {I K : Type*} [Fintype I] [DecidableEq I]
      [Fintype K] [Nonempty K], StrongCoverCuts G P d → k ≤ d → 0 < k →
      (∀ u, CoreDegree G P u = k) → Budget ε P G F J extra →
      ∀ (v : V n × Bool) (e f : I ↪ V n) (U : Finset I) (L B : K → Finset (V n)) (s : K → ℕ),
      let m := (physicalSheet P v true).card
      let x := (k:ℝ)/m
      let c := ε*n-((F.card+extra:ℕ):ℝ)
      let δ := (k:ℝ)/(2*U.card)
      let R := survivingRectangleRelation G.Adj J.Adj (fun _ => none)
      U.Nonempty → U.map f ⊆ physicalSheet P v false \ F →
      U.map e ⊆ physicalSheet P v true \ F →
      (∀ j, L j ⊆ physicalSheet P v false \ F ∧ B j ⊆ physicalSheet P v true \ F) →
      (∀ j, ((L j).card:ℝ)+(B j).card ≤ C*s j) →
      (∀ j, H/x^6 ≤ s j) → ∑ j, s j = U.card →
      (1-(coreRectangleGain k m/32768)/4)*m ≤ (U.card:ℝ) →
      2*(((m-U.card:ℕ):ℝ)+c+1) ≤ k → (c+1)*m ≤ (coreRectangleMass k m/32768)*m^2/2 →
      x/2 ≤ δ ∧ δ ≤ x ∧ ∃ W : K → Finset I, SheetPoolPartition U W ∧
      ∀ j, (W j).card = s j ∧ TwoSidedRectangle R ((W j).map f) ((W j).map e)
        (narrowSampleGain x) (narrowSampleMass x) (narrowSampleWindow x) ∧
        (∀ u ∈ L j ∪ (W j).map f, neighborCountRange ((W j).map e) (R u) δ 2) ∧
        (∀ u ∈ B j ∪ (W j).map e, neighborCountRange ((W j).map f) (fun w => R w u) δ 2) := by
  obtain ⟨H,hH,run⟩ := narrow_sixth_power_physical_layers C hC
  refine ⟨H,hH,?_⟩
  intro n d k G J P F extra ε I K _ _ _ _ cuts kd hk core budget v e f U L B s m x c δ R
    hU left right loc load scale sum keep room mass
  classical
  obtain ⟨i,hi⟩ := hU
  let i₀ : ↥U := ⟨i,hi⟩
  letI : Nonempty ↥U := ⟨i₀⟩
  let orderIndex := Fintype.equivFin ↥U
  letI : LinearOrder ↥U := LinearOrder.lift' orderIndex orderIndex.injective
  let u := restrictedPoolEmbedding f U
  let w := restrictedPoolEmbedding e U
  let Z (j : K) := ↥(L j) ⊕ ↥(B j)
  let l (j : K) : Z j → V n := Sum.elim Subtype.val (fun _ => f i)
  let b (j : K) : Z j → V n := Sum.elim (fun _ => e i) Subtype.val
  have lsub : Finset.univ.map u ⊆ physicalSheet P v false \ F := by rwa [restrictedPool_image]
  have rsub : Finset.univ.map w ⊆ physicalSheet P v true \ F := by rwa [restrictedPool_image]
  have fl (j) (a : Z j) : l j a ∈ physicalSheet P v false \ F := by
    rcases a with a|a
    · exact (loc j).1 a.property
    · exact left (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  have fr (j) (a : Z j) : b j a ∈ physicalSheet P v true \ F := by
    rcases a with a|a
    · exact right (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    · exact (loc j).2 a.property
  obtain ⟨lo,top,_,T,data,unique,_,_⟩ := run cuts kd hk core budget v u w (fun _ => none)
    (by simp) (fun _ h => (Finset.mem_sdiff.mp (lsub h)).1)
    (fun _ h => (Finset.mem_sdiff.mp (rsub h)).1)
    (Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp (lsub h)).2))
    (Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp (rsub h)).2))
    (by simpa only [Fintype.card_coe] using keep) (by simpa only [Fintype.card_coe] using room)
    mass Z l b s fl fr (by simpa [Z] using load) scale (by simpa only [Fintype.card_coe] using sum)
  let W (j : K) := (T j).map (sheetInclusion U)
  have eq (j : K) (g : I ↪ V n) : (W j).map g = (T j).map (restrictedPoolEmbedding g U) :=
    Finset.map_map _ _ _
  have part : SheetPoolPartition U W := by
    constructor
    · intro j y hy
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hy
      exact a.property
    · intro y hy
      have mm (j : K) : y ∈ W j ↔ (⟨y,hy⟩ : ↥U) ∈ T j := by
        constructor
        · intro h
          obtain ⟨a,ha,he⟩ := Finset.mem_map.mp h
          exact (Subtype.ext he : a=⟨y,hy⟩) ▸ ha
        · exact fun h => Finset.mem_map.mpr ⟨⟨y,hy⟩,h,rfl⟩
      obtain ⟨j,hj,uniq⟩ := unique ⟨y,hy⟩
      exact ⟨j,(mm j).mpr hj,fun k hk => uniq k ((mm k).mp hk)⟩
  have win : coreRectangleWindow k m = x/16 := by unfold coreRectangleWindow; dsimp only [x]; ring
  have gain : coreRectangleGain k m = x/2560 := by unfold coreRectangleGain; rw [win]; ring
  have mss : coreRectangleMass k m = x^2/5120 := by unfold coreRectangleMass; rw [win]; ring
  have g : ((coreRectangleGain k m/32768)/2)/2 = narrowSampleGain x := by rw [gain]; unfold narrowSampleGain; ring
  have z : ((coreRectangleMass k m/32768)/2)/64 = narrowSampleMass x := by rw [mss]; unfold narrowSampleMass; ring
  have q : 2*(2*(coreRectangleWindow k m/32768)) = narrowSampleWindow x := by rw [win]; unfold narrowSampleWindow; ring
  refine ⟨by simpa only [δ,Fintype.card_coe] using lo,by simpa only [δ,Fintype.card_coe] using top,W,part,?_⟩
  intro j
  refine ⟨(Finset.card_map _).trans (data j).1,?_,?_,?_⟩
  · rw [eq,eq,← g,← z,← q]
    exact (data j).2.2.2.1
  · intro y hy
    rw [eq]
    apply (show neighborCountRange ((T j).map w) (R y) ((k:ℝ)/(2*Fintype.card ↥U)) 2 →
      neighborCountRange ((T j).map w) (R y) δ 2 by simp [δ]) ((data j).2.2.2.2.1 y ?_)
    rcases Finset.mem_union.mp hy with ha|hs
    · exact Or.inr ⟨Sum.inl ⟨y,ha⟩,rfl⟩
    · exact Or.inl (eq j f ▸ hs)
  · intro y hy
    rw [eq]
    apply (show neighborCountRange ((T j).map u) (fun v => R v y) ((k:ℝ)/(2*Fintype.card ↥U)) 2 →
      neighborCountRange ((T j).map u) (fun v => R v y) δ 2 by simp [δ]) ((data j).2.2.2.2.2 y ?_)
    rcases Finset.mem_union.mp hy with ha|hs
    · exact Or.inr ⟨Sum.inr ⟨y,ha⟩,rfl⟩
    · exact Or.inl (eq j e ▸ hs)


/-- Sample precisely the unmatched-by-reservation indices of a protected matching.
The physical survivor layers on the two sheets have their exact separate quotas;
all original terminals belong to their owner, outside both free samples. -/
theorem paired_visit_samples (C : ℝ) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧ ∀ {n d k : ℕ} {G J : SimpleGraph (V n)} {P : Partition n}
      {F : Finset (V n)} {extra : ℕ} {ε : ℝ} {I K : Type*} [Fintype I] [DecidableEq I]
      [Fintype K] [Nonempty K], StrongCoverCuts G P d → k ≤ d → 0 < k →
      (∀ u, CoreDegree G P u = k) → Budget ε P G F J extra →
      ∀ (v : V n × Bool) (e f : I ↪ V n) (D : Finset (V n)) (layer : K → Finset (V n))
        (Q : Finset I) (plus minus res s : K → ℕ),
      let U := freePairPool e f (F ∪ D) \ Q
      let m := (physicalSheet P v true).card
      let x := (k:ℝ)/m
      let c := ε*n-((F.card+extra:ℕ):ℝ)
      let δ := (k:ℝ)/(2*U.card)
      let R := survivingRectangleRelation G.Adj J.Adj (fun _ => none)
      let N := fun j => (matchedTerminalPairs e f (layer j)).card
      Finset.univ.map f = physicalSheet P v false → Finset.univ.map e = physicalSheet P v true →
      Disjoint F D → (∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D)) → Q ⊆ freePairPool e f (F ∪ D) →
      SheetPoolPartition D layer →
      ((Σ j, Fin (plus j) ⊕ Fin (res j)) ≃ ↥(matchedSingletonPool e f F Q)) →
      ((Σ j, Fin (minus j) ⊕ Fin (res j)) ≃ ↥(matchedSingletonPool f e F Q)) →
      U.Nonempty → (∀ j, (2*(N j):ℝ)+plus j+minus j+2*(res j:ℝ) ≤ C*s j) →
      (∀ j, H/x^6 ≤ s j) → ∑ j, s j = U.card →
      (1-(coreRectangleGain k m/32768)/4)*m ≤ (U.card:ℝ) →
      2*(((m-U.card:ℕ):ℝ)+c+1) ≤ k → (c+1)*m ≤ (coreRectangleMass k m/32768)*m^2/2 →
      x/2 ≤ δ ∧ δ ≤ x ∧ ∃ (A B S T : K → Finset (V n)),
        SheetPoolPartition (physicalSheet P v false \ F) A ∧
        SheetPoolPartition (physicalSheet P v true \ F) B ∧
        ∀ j, (A j).card = N j + minus j + res j + s j ∧
          (B j).card = N j + plus j + res j + s j ∧
          (S j).card = s j ∧ (T j).card = s j ∧ S j ⊆ A j ∧ T j ⊆ B j ∧
          Disjoint D (S j ∪ T j) ∧
          layer j ∩ physicalSheet P v false ⊆ A j ∧ layer j ∩ physicalSheet P v true ⊆ B j ∧
          TwoSidedRectangle R (S j) (T j) (narrowSampleGain x) (narrowSampleMass x) (narrowSampleWindow x) ∧
          (∀ u ∈ A j, neighborCountRange (T j) (R u) δ 2) ∧
          (∀ u ∈ B j, neighborCountRange (S j) (fun w => R w u) δ 2) := by
  obtain ⟨H,hH,run⟩ := paired_free_anchor_samples C hC
  refine ⟨H,hH,?_⟩
  intro n d k G J P F extra ε I K _ _ _ _ cuts kd hk core budget v e f D layer Q plus minus res s
    U m x c δ R N lf rt fd protect sub owner Ep Em hU load scale sum keep room mass
  classical
  have swapPool : freePairPool f e (F ∪ D) = freePairPool e f (F ∪ D) := by
    ext i; simp only [freePairPool_endpoints,and_comm]
  have swapT (j : K) : matchedTerminalPairs f e (layer j) = matchedTerminalPairs e f (layer j) := Finset.union_comm _ _
  have swapSub : Q ⊆ freePairPool f e (F ∪ D) := swapPool.symm ▸ sub
  have swapProtect (i) : ¬ (f i ∈ F ∪ D ∧ e i ∈ F ∪ D) := fun h => protect i ⟨h.2,h.1⟩
  let L (j) := (matchedTerminalPairs f e (layer j)).map f ∪ sheetSlotGroup Em j
  let B (j) := (matchedTerminalPairs e f (layer j)).map e ∪ sheetSlotGroup Ep j
  have lData (j) := paired_sheet_anchor_locations f e F D Q fd swapProtect swapSub layer owner minus res Em j
  have rData (j) := paired_sheet_anchor_locations e f F D Q fd protect sub layer owner plus res Ep j
  have left : U.map f ⊆ physicalSheet P v false \ F := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    have hs := (freePairPool_endpoints e f (F ∪ D) j).mp (Finset.mem_sdiff.mp hj).1
    exact Finset.mem_sdiff.mpr ⟨lf ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩,
      fun h => hs.2 (Finset.mem_union_left _ h)⟩
  have right : U.map e ⊆ physicalSheet P v true \ F := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    have hs := (freePairPool_endpoints e f (F ∪ D) j).mp (Finset.mem_sdiff.mp hj).1
    exact Finset.mem_sdiff.mpr ⟨rt ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩,
      fun h => hs.1 (Finset.mem_union_left _ h)⟩
  have paid (j) : ((L j).card:ℝ)+(B j).card ≤ C*s j := by
    have a := (Nat.cast_le (α:=ℝ)).mpr (lData j).2.2
    have b := (Nat.cast_le (α:=ℝ)).mpr (rData j).2.2
    change ((L j).card:ℝ) ≤ (((matchedTerminalPairs f e (layer j)).card + minus j + res j : ℕ):ℝ) at a
    rw [swapT j] at a
    change ((L j).card:ℝ) ≤ ((N j + minus j + res j : ℕ):ℝ) at a
    change ((B j).card:ℝ) ≤ ((N j + plus j + res j : ℕ):ℝ) at b
    push_cast at a b
    linarith only [a,b,load j]
  obtain ⟨lo,top,W,part,data⟩ := run cuts kd hk core budget v e f U L B s hU left right
    (fun j => ⟨lf ▸ (lData j).1,rt ▸ (rData j).1⟩) paid scale sum keep room mass
  have lpart : SheetPoolPartition (freePairPool f e (F ∪ D) \ Q) W := by rw [swapPool]; exact part
  obtain ⟨al,cl⟩ := assemble_paired_surviving_sheet f e F D Q fd swapProtect swapSub layer owner minus res Em W lpart
  obtain ⟨ar,cr⟩ := assemble_paired_surviving_sheet e f F D Q fd protect sub layer owner plus res Ep W part
  rw [lf] at al
  rw [rt] at ar
  refine ⟨lo,top,fun j => L j ∪ (W j).map f,fun j => B j ∪ (W j).map e,
    fun j => (W j).map f,fun j => (W j).map e,al,ar,?_⟩
  intro j
  have avoid : Disjoint D ((W j).map f ∪ (W j).map e) := by
    apply Finset.disjoint_left.mpr
    intro u hd hu
    rcases Finset.mem_union.mp hu with hf|he
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hf
      exact ((freePairPool_endpoints e f (F ∪ D) i).mp (Finset.mem_sdiff.mp (part.1 j hi)).1).2
        (Finset.mem_union_right _ hd)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
      exact ((freePairPool_endpoints e f (F ∪ D) i).mp (Finset.mem_sdiff.mp (part.1 j hi)).1).1
        (Finset.mem_union_right _ hd)
  refine ⟨(cl j).trans ?_,(cr j).trans ?_,(Finset.card_map _).trans (data j).1,
    (Finset.card_map _).trans (data j).1,Finset.subset_union_right,Finset.subset_union_right,avoid,
    ?_,?_,(data j).2.1,(data j).2.2.1,(data j).2.2.2⟩
  · rw [swapT,(data j).1]
  · rw [(data j).1]
  · rw [← lf]
    exact (lData j).2.1.trans Finset.subset_union_left
  · rw [← rt]
    exact (rData j).2.1.trans Finset.subset_union_left

end
end DenseVTSpanning
