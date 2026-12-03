module

public import SL_CoreProtectedMatching
public import SL_MatchingDiagonal

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section
variable {W : Type*} [DecidableEq W]

def sheetInclusion (A : Finset W) : ↥A ↪ W :=
  ⟨Subtype.val,Subtype.val_injective⟩

def matchedProjection {A B : Finset W} (μ : ↥A ≃ ↥B) : ↥A ↪ W :=
  μ.toEmbedding.trans (sheetInclusion B)

theorem matching_projections_cover {A B : Finset W} (μ : ↥A ≃ ↥B) :
    Finset.univ.map (sheetInclusion A) = A ∧ Finset.univ.map (matchedProjection μ) = B := by
  constructor
  · ext u
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact i.property
    · intro hu
      exact Finset.mem_map.mpr ⟨⟨u,hu⟩,Finset.mem_univ _,rfl⟩
  · ext v
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact (μ i).property
    · intro hv
      exact Finset.mem_map.mpr ⟨μ.symm ⟨v,hv⟩,Finset.mem_univ _,
        congrArg Subtype.val (μ.apply_symm_apply ⟨v,hv⟩)⟩

/-- Construct the protected matching from the structural cuts and index its
intact pairs canonically. Every surviving pair gives an actual good edge,
its two ends avoid reserved vertices, and at most two indices per removed
vertex are lost. -/
theorem protected_matching_free_pairs {n d k : ℕ} {G J : SimpleGraph (V n)} {P : Partition n}
    {F : Finset (V n)} {extra : ℕ} {ε : ℝ} (hcut : StrongCoverCuts G P d)
    (hkd : k ≤ d) (hk : 0 < k) (hdegree : ∀ u, CoreDegree G P u = k)
    (hbudget : Budget ε P G F J extra) (x : V n × Bool)
    (S T anchors : Finset (V n)) :
    let A := physicalSheet P x false
    let B := physicalSheet P x true
    let m := B.card
    let c := ε*n - ((F.card + extra : ℕ) : ℝ)
    let τ := coreRectangleWindow k m
    let β := coreRectangleMass k m
    (c+1)*m ≤ β*m^2/2 →
    2*τ*m + (max S.card T.card : ℕ) + c + 1 ≤ k →
    (S.card : ℝ)*T.card < (β/2)*m^2 →
    ∃ μ : ↥A ≃ ↥B,
      let e := sheetInclusion A
      let f := matchedProjection μ
      let U := freePairPool e f (F ∪ anchors)
      (∀ i, G.Adj (e i) (f i) ∧ ¬ J.Adj (e i) (f i) ∧ ¬ (e i ∈ S ∧ f i ∈ T)) ∧
      (Finset.univ.map e = A ∧ Finset.univ.map f = B) ∧
      A.card ≤ U.card + 2*(F.card+anchors.card) ∧
      ∀ i ∈ U, GoodEdge G J F (e i) (f i) ∧
        ¬ (e i ∈ S ∧ f i ∈ T) ∧ e i ∉ anchors ∧ f i ∉ anchors := by
  intro A B m c τ β hmass hslack hprot
  obtain ⟨μ,hμ⟩ := physical_sheet_protected_matching hcut hkd hk hdegree hbudget x S T
    hmass hslack hprot
  let e := sheetInclusion A
  let f := matchedProjection μ
  let U := freePairPool e f (F ∪ anchors)
  refine ⟨μ,hμ,matching_projections_cover μ,?_,?_⟩
  · have hl := freePairPool_loss e f (F ∪ anchors)
    change Fintype.card ↥A ≤ U.card+2*(F ∪ anchors).card at hl
    rw [Fintype.card_coe] at hl
    have h := Finset.card_union_le F anchors
    change A.card ≤ U.card + 2*(F.card+anchors.card)
    omega
  · intro i hi
    obtain ⟨he,hf⟩ := (freePairPool_endpoints e f _ i).mp hi
    obtain ⟨hG,hJ,hST⟩ := hμ i
    exact ⟨⟨fun h => he (Finset.mem_union_left _ h),fun h => hf (Finset.mem_union_left _ h),
      hG,hJ⟩,hST,fun h => he (Finset.mem_union_right _ h),fun h => hf (Finset.mem_union_right _ h)⟩

end
end DenseVTSpanning
