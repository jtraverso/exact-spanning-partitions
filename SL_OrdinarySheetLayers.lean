module

public import SL_SubpoolSixthLayers
public import SL_PhysicalLossBudget
public import SL_MatchedSheetConstruction

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
open PermutationSampling
noncomputable section

/-- In an ordinary block the population is the set of unreserved surviving
vertices itself. Its two identity projections sample the same group, and
every unreserved survivor belongs to just one group. -/
theorem ordinary_sheet_layers (C : ℝ) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧ ∀ {n d k : ℕ} {G J : SimpleGraph (V n)} {P : Partition n}
      {F : Finset (V n)} {extra : ℕ} {ε : ℝ},
      StrongCoverCuts G P d → k ≤ d → 0 < k → (∀ u, CoreDegree G P u = k) →
      Budget ε P G F J extra → P.paired = false →
      ∀ (x : V n × Bool) (D : Finset (V n)),
      let B := physicalSheet P x true
      let m := B.card
      let t := (k:ℝ)/m
      let c := ε*n-((F.card+extra:ℕ):ℝ)
      let S := B \ (F ∪ D)
      let rel := survivingRectangleRelation G.Adj J.Adj (fun _ => none)
      let a := (k:ℝ)/(2*S.card)
      (F.card:ℝ)+D.card+c+1 ≤ t^2*m/100000 →
      ∀ {T : Type*} [Fintype T] [Nonempty T] (Z : T → Type*) [∀ i, Fintype (Z i)]
        (anchor : ∀ i, Z i → V n) (sizes : T → ℕ),
        (∀ i z, anchor i z ∈ B ∧ anchor i z ∈ D ∧ anchor i z ∉ F) →
        (∀ i, (Fintype.card (Z i) : ℝ) ≤ C*sizes i) →
        (∀ i, H/t^6 ≤ sizes i) → ∑ i, sizes i = S.card →
        ∃ W : T → Finset (V n), (∀ v, v ∈ S ↔ ∃ i, v ∈ W i) ∧
          (∀ v ∈ S, ∃! i, v ∈ W i) ∧
          ∀ i, (W i).card = sizes i ∧ TwoSidedRectangle rel (W i) (W i)
            ((coreRectangleGain k m/2)/2) ((coreRectangleMass k m/2)/64)
            (2*(2*coreRectangleWindow k m)) ∧
            ∀ u, u ∈ W i ∨ u ∈ Set.range (anchor i) → neighborCountRange (W i) (rel u) a 2 := by
  obtain ⟨H,hH,hsample⟩ := sixth_power_physical_subpool_layers C hC
  refine ⟨H,hH,?_⟩
  intro n d k G J P F extra ε hcut hkd hk hdeg hbudget hord x D B m t c S rel a hloss
  intro T _ _ Z _ anchor sizes hanchor hanchors hsizes hsum
  have heq : physicalSheet P x false = B := by
    ext v
    simp [physicalSheet, B, SameLift, hord]
  obtain ⟨hkm,hrect⟩ := physical_sheet_core_rectangles hcut hkd hk hdeg x
  change k ≤ m at hkm
  let g := coreRectangleGain k m
  let β := coreRectangleMass k m
  let τ := coreRectangleWindow k m
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (hk.trans_le hkm)
  have ht : 0 < t := div_pos (Nat.cast_pos.mpr hk) hm
  have ht1 : t ≤ 1 := (div_le_one hm).mpr (Nat.cast_le.mpr hkm)
  obtain ⟨j,_,hj⟩ := budget_internal_degree_witness hbudget
  have hc : 0 ≤ c := by dsimp only [c]; push_cast at hj ⊢; linarith only [hj,Nat.cast_nonneg j (α := ℝ)]
  let p := (F.card:ℝ)+D.card
  obtain ⟨hkeep,hroom,hfault,_,_,hrem⟩ := physical_loss_budget hk hkm p c (by dsimp [p]; positivity) hc hloss
  have hbal : B.card = m := rfl
  have hdiff : m ≤ S.card + (F.card+D.card) := by
    have hs := Finset.card_sdiff_add_card_inter B (F ∪ D)
    have hsub := Finset.card_le_card (Finset.inter_subset_right : B ∩ (F ∪ D) ⊆ F ∪ D)
    have hFD := Finset.card_union_le F D
    change B.card ≤ (B \ (F ∪ D)).card + (F.card+D.card)
    omega
  have hS : 0 < S.card := by
    have hp : F.card+D.card < m := by exact_mod_cast
      (show (F.card:ℝ)+D.card < m by dsimp only [p] at hrem; linarith only [hrem,hm])
    omega
  obtain ⟨v₀,hv₀⟩ := Finset.card_pos.mp hS
  letI : Nonempty ↥S := ⟨⟨v₀,hv₀⟩⟩
  let e := sheetInclusion S
  have hmap : Finset.univ.map e = S := (matching_projections_cover (Equiv.refl ↥S)).1
  have hSm : S.card ≤ m := Finset.card_le_card Finset.sdiff_subset
  have hN : Fintype.card ↥S = S.card := Fintype.card_coe _
  have hdifR : (m:ℝ) ≤ S.card + p := by dsimp [p]; exact_mod_cast hdiff
  have hret : (1-g/4)*(m:ℝ) ≤ S.card := by linarith only [hdifR,hkeep,show 0 ≤ p by dsimp [p]; positivity]
  have hcost : 2*((((m-S.card : ℕ) : ℝ))+c+1) ≤ k := by
    have hsub : m-S.card ≤ F.card+D.card := by omega
    have hsubR : ((m-S.card : ℕ) : ℝ) ≤ p := by
      dsimp only [p]
      exact_mod_cast hsub
    linarith only [hsubR,hroom,show 0 ≤ p by dsimp [p]; positivity]
  have hsub : Finset.univ.map e ⊆ B := by rw [hmap]; exact Finset.sdiff_subset
  have hfree : Disjoint (Finset.univ.map e) F := by
    rw [hmap]; exact Finset.disjoint_left.mpr (fun _ h hF => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hF))
  have hanc (i : T) (z : Z i) : anchor i z ∈ B \ F :=
    Finset.mem_sdiff.mpr ⟨(hanchor i z).1,(hanchor i z).2.2⟩
  obtain ⟨W,hW,hcover,hmapped,_⟩ := hsample hcut hkd hk hdeg hbudget x e e (fun _ => none) (by simp)
    (by rw [heq]; exact hsub) hsub hfree hfree
    (by simpa only [hN] using hret) (by simpa only [hN] using hcost) hfault Z anchor anchor sizes
    (fun i z => by rw [heq]; exact hanc i z) hanc hanchors hsizes (hsum.trans hN.symm)
  rw [hmap] at hmapped
  refine ⟨fun i => (W i).map e, ?_, hmapped,?_⟩
  · intro v
    refine ⟨fun hv => (hmapped v hv).exists,?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hi
    exact z.property
  · intro i
    refine ⟨(Finset.card_map _).trans (hW i).1, (hW i).2.2.2.1,?_⟩
    simpa only [hN] using (hW i).2.2.2.2.1

end
end DenseVTSpanning
