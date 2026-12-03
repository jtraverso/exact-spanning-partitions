module

public import SL_MatchedSheetConstruction
public import SL_PhysicalGoodLayers
public import SL_ProjectedLayerCertificate
public import SL_ProtectedPoolCount
public import SL_SubpoolSixthLayers
public import SL_PhysicalLossBudget

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
open PermutationSampling
noncomputable section

/-- At local density k/m an intact, protected matching on an actual sheet
can be chosen before the group sizes. On its surviving indices the group
order H/(k/m)^6 suffices simultaneously for both physical directions and
the prescribed anchor rows. The number of groups is unrestricted. -/
theorem protected_matched_sheet_layers (C : ℝ) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧
    ∀ {n d k : ℕ} {G J : SimpleGraph (V n)} {P : Partition n}
      {F : Finset (V n)} {extra : ℕ} {ε : ℝ},
      StrongCoverCuts G P d → k ≤ d → 0 < k → (∀ u, CoreDegree G P u = k) →
      Budget ε P G F J extra →
      ∀ (x : V n × Bool) (D : Finset (V n)),
      let A := physicalSheet P x false
      let B := physicalSheet P x true
      let m := B.card
      let t := (k:ℝ)/m
      let c := ε*n-((F.card+extra:ℕ):ℝ)
      (F.card:ℝ)+D.card+c+1 ≤ t^2*m/100000 →
      ∃ μ : ↥A ≃ ↥B,
        let e := sheetInclusion A
        let f := matchedProjection μ
        let S := freePairPool e f (F ∪ D)
        let l := restrictedPoolEmbedding e S
        let r := restrictedPoolEmbedding f S
        let diag := matchingDiagonal e f
        let rel := survivingRectangleRelation G.Adj J.Adj diag
        let a := (k:ℝ)/(2*S.card)
        let g := coreRectangleGain k m
        let β := coreRectangleMass k m
        let τ := coreRectangleWindow k m
        (∀ z : ↥A, G.Adj (e z) (f z) ∧ ¬ J.Adj (e z) (f z) ∧
          ¬ (e z ∈ F ∪ D ∧ f z ∈ F ∪ D)) ∧
        S.card + (A ∩ (F ∪ D)).card + (B ∩ (F ∪ D)).card = m ∧
        (∀ z ∈ S, GoodEdge G J F (e z) (f z) ∧ e z ∉ D ∧ f z ∉ D) ∧
        ∀ {T : Type*} [Fintype T] [Nonempty T] (Z : T → Type*) [∀ i, Fintype (Z i)]
          (left right : ∀ i, Z i → V n) (sizes : T → ℕ),
          (∀ i z, left i z ∈ A ∧ left i z ∈ D ∧ left i z ∉ F) →
          (∀ i z, right i z ∈ B ∧ right i z ∈ D ∧ right i z ∉ F) →
          (∀ i, (Fintype.card (Z i) : ℝ) ≤ C*sizes i) →
          (∀ i, H/t^6 ≤ sizes i) →
          (∑ i, sizes i) + (A ∩ (F ∪ D)).card + (B ∩ (F ∪ D)).card = m →
          ∃ W : T → Finset ↥S,
            (∀ i, (W i).card = sizes i ∧
              TwoSidedRectangle rel ((W i).map l) ((W i).map r) ((g/2)/2) ((β/2)/64) (2*(2*τ)) ∧
              (∀ u, u ∈ (W i).map l ∨ u ∈ Set.range (left i) →
                neighborCountRange ((W i).map r) (rel u) a 2) ∧
              (∀ v, v ∈ (W i).map r ∨ v ∈ Set.range (right i) →
                neighborCountRange ((W i).map l) (fun u => rel u v) a 2)) ∧
            (∀ z, ∃! i, z ∈ W i) ∧
            (∀ u ∈ Finset.univ.map l, ∃! i, u ∈ (W i).map l) ∧
            (∀ v ∈ Finset.univ.map r, ∃! i, v ∈ (W i).map r) := by
  obtain ⟨H,hH,huniv⟩ := sixth_power_physical_subpool_layers C hC
  refine ⟨H,hH,?_⟩
  intro n d k G J P F extra ε hcut hkd hk hdeg hbudget x D A B m t c hloss
  let p : ℝ := (F.card:ℝ)+D.card
  let g := coreRectangleGain k m
  let τ := coreRectangleWindow k m
  have hkm := (physical_sheet_core_rectangles hcut hkd hk hdeg x).1
  change k ≤ m at hkm
  obtain ⟨j,_,hj⟩ := budget_internal_degree_witness hbudget
  have hc : 0 ≤ c := by
    dsimp only [c]
    push_cast at hj ⊢
    linarith only [hj,Nat.cast_nonneg j (α := ℝ)]
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  obtain ⟨hkeep,hroom,hfault,hslack,hprod,hrem⟩ := physical_loss_budget hk hkm p c hp hc hloss
  have hFD : ((F ∪ D).card : ℝ) ≤ p := by
    change ((F ∪ D).card : ℝ) ≤ (F.card : ℝ) + D.card
    exact_mod_cast Finset.card_union_le F D
  have hprot := (pow_le_pow_left₀ (Nat.cast_nonneg _) hFD 2).trans_lt hprod
  obtain ⟨μ,hAllPairs,⟨hel,hfr⟩,hcards,hmatch⟩ := protected_matching_free_pairs
    hcut hkd hk hdeg hbudget x (F ∪ D) (F ∪ D) D hfault
    (by simpa only [max_self] using (show 2*τ*m+((F ∪ D).card:ℝ)+c+1 ≤ k by linarith only [hslack,hFD]))
    (by simpa only [pow_two] using hprot)
  let e := sheetInclusion A
  let f := matchedProjection μ
  let S := freePairPool e f (F ∪ D)
  let l := restrictedPoolEmbedding e S
  let r := restrictedPoolEmbedding f S
  let diag := matchingDiagonal e f
  have hbal : A.card = m := physical_sheet_card_eq P hk hdeg x
  have hfull : Fintype.card ↥A = m := (Fintype.card_coe _).trans hbal
  have hrem' : 2*(F.card+D.card) < Fintype.card ↥A := by
    rw [hfull]
    change 2*((F.card:ℝ)+D.card) < (m:ℝ) at hrem
    exact_mod_cast hrem
  obtain ⟨hSne,_⟩ := freePairPool_survives e f F D hrem'
  letI : Nonempty ↥S := ⟨⟨hSne.choose,hSne.choose_spec⟩⟩
  have hNF : Fintype.card ↥S = S.card := Fintype.card_coe _
  obtain ⟨hle,hri,hret,_,_⟩ := matched_sheet_pool_geometry P x e f F D g c k hel hfr
    (by rw [hfull]; linarith only [hkeep]) hroom
  change (1-g/4)*(A.card:ℝ) ≤ Fintype.card ↥S at hret
  have hleftFree : Disjoint (Finset.univ.map l) F := by
    apply Finset.disjoint_left.mpr
    intro u hu huF
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hu
    exact (hmatch i.val i.property).1.1 huF
  have hrightFree : Disjoint (Finset.univ.map r) F := by
    apply Finset.disjoint_left.mpr
    intro v hv hvF
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    exact (hmatch i.val i.property).1.2.1 hvF
  have hexact : S.card + (A ∩ (F ∪ D)).card + (B ∩ (F ∪ D)).card = m := by
    have h := freePairPool_protected_count e f (F ∪ D) (fun z => (hAllPairs z).2.2)
    rw [hel,hfr,hfull] at h
    exact h
  have hlossN : m - S.card ≤ 2*(F.card+D.card) := by
    change A.card ≤ S.card + 2*(F.card+D.card) at hcards
    omega
  have hlossR : ((m-Fintype.card ↥S : ℕ):ℝ) ≤ 2*p := by
    rw [hNF]
    change ((m-S.card:ℕ):ℝ) ≤ 2*((F.card:ℝ)+D.card)
    exact_mod_cast hlossN
  refine ⟨μ,hAllPairs,hexact,fun z hz => ⟨(hmatch z hz).1,(hmatch z hz).2.2⟩,?_⟩
  intro T _ _ Z _ left right sizes hL hR hanchors hsizes hsum
  have htotal : ∑ i, sizes i = S.card := by omega
  rw [hbal] at hret
  have hroomS : 2*(((m-Fintype.card ↥S : ℕ):ℝ)+c+1) ≤ k := by
    linarith only [hlossR,hroom]
  obtain ⟨W,hW,hcover,hcl,hcr⟩ := huniv hcut hkd hk hdeg hbudget x l r diag
    (matchingDiagonal_injective e f) hle hri hleftFree hrightFree
    hret hroomS hfault Z left right sizes
    (fun i z => Finset.mem_sdiff.mpr ⟨(hL i z).1,(hL i z).2.2⟩)
    (fun i z => Finset.mem_sdiff.mpr ⟨(hR i z).1,(hR i z).2.2⟩)
    hanchors hsizes (htotal.trans hNF.symm)
  refine ⟨W,?_,hcover,hcl,hcr⟩
  intro i
  refine ⟨(hW i).1,?_⟩
  simpa only [hNF] using (hW i).2.2.2

end
end DenseVTSpanning
