module

public import SL_NarrowLayerSampling
public import SL_SampledIndexLinkage
public import SL_MatchedSheetConstruction

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Partition the unreserved vertices of an ordinary block. Each component gets
its specified number of vertices. Every one of its physical visit terminals
has the sampled degree required by the anchored spanning linkage theorem. -/
theorem ordinary_visit_samples (C : ℝ) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧
    ∀ {n d k : ℕ} {G J : SimpleGraph (V n)} {P : Partition n} {F : Finset (V n)}
      {extra : ℕ} {ε : ℝ} {T : Type*} [Fintype T] [Nonempty T],
      StrongCoverCuts G P d → k ≤ d → 0 < k → (∀ u, CoreDegree G P u = k) →
      Budget ε P G F J extra → P.paired = false →
      ∀ (v : V n × Bool) (anchors : T → Finset (V n)) (sizes : T → ℕ),
      let B := physicalSheet P v true
      let free := B \ (F ∪ Finset.univ.biUnion anchors)
      let x := (k:ℝ)/B.card
      let δ := (k:ℝ)/(2*free.card)
      let c := ε*n-((F.card+extra:ℕ):ℝ)
      let R := survivingRectangleRelation G.Adj J.Adj (fun _ => none)
      (∀ i, anchors i ⊆ B \ F) →
      (∀ i, ((anchors i).card:ℝ) ≤ C*sizes i) →
      (∀ i, H/x^6 ≤ sizes i) → ∑ i, sizes i = free.card →
      ((B.card-free.card:ℕ):ℝ)+c+1 ≤ x^2*B.card/1000000000000 →
      x/2 ≤ δ ∧ δ ≤ x ∧ ∃ S : T → Finset (V n),
        (∀ i, S i ⊆ free) ∧ (∀ u ∈ free, ∃! i, u ∈ S i) ∧
        ∀ i, (S i).card = sizes i ∧
          TwoSidedRectangle R (S i) (S i) (narrowSampleGain x) (narrowSampleMass x)
            (narrowSampleWindow x) ∧
          ∀ u ∈ S i ∪ anchors i, neighborCountRange (S i) (R u) δ 2 := by
  obtain ⟨H,hH,run⟩ := narrow_sixth_power_physical_layers C hC
  refine ⟨H,hH,?_⟩
  intro n d k G J P F extra ε T _ _ cuts kd hk hd budget hp v anchors sizes B free x δ c R
    loc load scale total loss
  classical
  have kB : k ≤ B.card := (physical_sheet_core_rectangles cuts kd hk hd v).1
  have mpos : (0:ℝ) < B.card := Nat.cast_pos.mpr (hk.trans_le kB)
  have xpos : 0 < x := div_pos (Nat.cast_pos.mpr hk) mpos
  have xone : x ≤ 1 := (div_le_one mpos).mpr (Nat.cast_le.mpr kB)
  have x2 : x^2 ≤ x := by nlinarith only [mul_nonneg xpos.le (sub_nonneg.mpr xone)]
  have xk : x*(B.card:ℝ) = k := div_mul_cancel₀ _ mpos.ne'
  obtain ⟨j,_,hj⟩ := budget_internal_degree_witness budget
  have cpos : 0 ≤ c := by dsimp only [c]; push_cast at hj ⊢; linarith only [hj,Nat.cast_nonneg j (α:=ℝ)]
  have sub : free ⊆ B := Finset.sdiff_subset
  have leq := Finset.card_le_card sub
  have lose : ((B.card-free.card:ℕ):ℝ) = B.card-(free.card:ℝ) := Nat.cast_sub leq
  rw [lose] at loss
  have ord : 0 < free.card := by
    by_contra! hempty
    have h0 : free.card = 0 := by omega
    rw [h0,Nat.cast_zero] at loss
    have x21 := x2.trans xone
    nlinarith only [loss,cpos,mpos.le,mul_le_mul_of_nonneg_right x21 mpos.le]
  obtain ⟨u₀,hu₀⟩ := Finset.card_pos.mp ord
  letI : Nonempty ↥free := ⟨⟨u₀,hu₀⟩⟩
  let e := sheetInclusion free
  have image : Finset.univ.map e = free := (matching_projections_cover (Equiv.refl ↥free)).1
  have same : physicalSheet P v false = B := by ext u; simp [physicalSheet,B,SameLift,hp]
  have clean : Disjoint (Finset.univ.map e) F := by
    rw [image]
    exact Finset.disjoint_left.mpr (fun _ hu hF => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ hF))
  have subset : Finset.univ.map e ⊆ B := by rw [image]; exact sub
  let Z := fun i => ↥(anchors i)
  let anchor := fun (i : T) (z : Z i) => z.val
  have window : coreRectangleWindow k B.card = x/16 := by unfold coreRectangleWindow; dsimp only [x]; ring
  have gain : coreRectangleGain k B.card = x/2560 := by unfold coreRectangleGain; rw [window]; ring
  have mass : coreRectangleMass k B.card = x^2/5120 := by unfold coreRectangleMass; rw [window]; ring
  have x2m := mul_le_mul_of_nonneg_right x2 mpos.le
  have keep : (1-(coreRectangleGain k B.card/32768)/4)*(B.card:ℝ) ≤ Fintype.card ↥free := by
    rw [Fintype.card_coe,gain]
    nlinarith only [loss,cpos,x2m,mul_nonneg xpos.le mpos.le]
  have room : 2*((((B.card-Fintype.card ↥free:ℕ):ℝ))+c+1) ≤ k := by
    rw [Fintype.card_coe,lose]
    nlinarith only [loss,x2m,xk,mul_nonneg xpos.le mpos.le]
  have fault : (c+1)*B.card ≤ (coreRectangleMass k B.card/32768)*(B.card:ℝ)^2/2 := by
    rw [mass]
    have oc : c+1 ≤ x^2*B.card/1000000000000 := by linarith only [loss,(Nat.cast_le (α:=ℝ)).mpr leq]
    nlinarith only [mul_le_mul_of_nonneg_right oc mpos.le,mul_nonneg (sq_nonneg x) (sq_nonneg (B.card:ℝ))]
  obtain ⟨lo,hi,_,W,data,_,unique,_⟩ := run cuts kd hk hd budget v e e (fun _ => none) (by simp)
    (by rw [same]; exact subset) subset clean clean keep room fault Z anchor anchor sizes
    (fun i z => by rw [same]; exact loc i z.property) (fun i z => loc i z.property)
    (by simpa [Z] using load) scale (by simpa using total)
  refine ⟨by simpa [δ] using lo,by simpa [δ] using hi,fun i => (W i).map e,?_,?_,?_⟩
  · intro i u hu
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hu
    exact w.property
  · simpa only [image] using unique
  · intro i
    have g : ((coreRectangleGain k B.card/32768)/2)/2 = narrowSampleGain x := by
      rw [gain]; unfold narrowSampleGain; ring
    have b : ((coreRectangleMass k B.card/32768)/2)/64 = narrowSampleMass x := by
      rw [mass]; unfold narrowSampleMass; ring
    have w : 2*(2*(coreRectangleWindow k B.card/32768)) = narrowSampleWindow x := by
      rw [window]; unfold narrowSampleWindow; ring
    refine ⟨(Finset.card_map _).trans (data i).1,by rw [← g,← b,← w]; exact (data i).2.2.2.1,?_⟩
    intro u hu
    apply (show neighborCountRange ((W i).map e) (R u) ((k:ℝ)/(2*Fintype.card ↥free)) 2 →
      neighborCountRange ((W i).map e) (R u) δ 2 by simp [δ])
    apply (data i).2.2.2.2.1
    rcases Finset.mem_union.mp hu with h|h
    · exact Or.inl h
    · exact Or.inr ⟨⟨u,h⟩,rfl⟩

end
end DenseVTSpanning
