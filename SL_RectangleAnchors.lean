module

public import SL_RectangleRestriction

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

private theorem deleted_test_vertices {V : Type*} [DecidableEq V]
    (A B X : Finset V) (hA : A ⊆ B) (hX : X ⊆ B) :
    X.card ≤ (X ∩ A).card + (B.card - A.card) := by
  have h : X ⊆ (X ∩ A) ∪ (B \ A) := by
    intro x hx
    by_cases ha : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hX hx,ha⟩)
  simpa only [Finset.card_sdiff_of_subset hA] using
    (Finset.card_le_card h).trans (Finset.card_union_le _ _)

/-- Adjoining anchors to both sides of a good sample preserves its two-sided
rectangle lower bound. The original sample stays intact on each side. -/
theorem rectangle_adjoin_anchors {U V : Type*} [DecidableEq U] [DecidableEq V]
    (R : U → V → Prop) [DecidableRel R] (A A' : Finset U) (B B' : Finset V)
    (ha : A ⊆ A') (hb : B ⊆ B') (heq : A'.card = B'.card)
    (g b τ : ℝ) (ht : 0 ≤ τ) (ht1 : τ ≤ 1/4) (hg : 0 ≤ g) (hgt : g ≤ τ)
    (hb0 : 0 ≤ b) (hnew : (A'.card : ℝ) ≤ (1+g/8)*(A.card : ℝ))
    (hrect : TwoSidedRectangle R A B g b τ) :
    TwoSidedRectangle R A' B' (g/2) (b/2) (2*τ) := by
  let s : ℝ := A.card
  let t : ℝ := A'.card
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hst : s ≤ t := Nat.cast_le.mpr (Finset.card_le_card ha)
  have htn : t ≤ (1+g/8)*s := hnew
  have hd : t-s ≤ τ*s := by
    nlinarith only [htn, mul_nonneg (sub_nonneg.mpr hgt) hs, mul_nonneg ht hs]
  have h9 : t ≤ (9/8)*s := by
    nlinarith only [htn, mul_nonneg (show 0 ≤ 1-g by linarith) hs]
  have hsq : t^2 ≤ 2*s^2 := by
    nlinarith only [sq_nonneg s, mul_nonneg (sub_nonneg.mpr h9)
      (show 0 ≤ (9/8)*s+t by linarith)]
  refine ⟨heq, ?_⟩
  intro X hX Y hY hmid hnear
  have dx : (X.card : ℝ) ≤ ((X ∩ A).card : ℝ) + (t-s) := by
    have h := deleted_test_vertices A A' X ha hX
    simpa only [Nat.cast_add, Nat.cast_sub (Finset.card_le_card ha)] using
      (Nat.cast_le (α := ℝ)).mpr h
  have dy : (Y.card : ℝ) ≤ ((Y ∩ B).card : ℝ) + (t-s) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (deleted_test_vertices B B' Y hb hY)
    simp only [Nat.cast_add, Nat.cast_sub (Finset.card_le_card hb)] at h
    simpa only [← heq, ← hrect.1] using h
  have keep {x z : ℝ} (hz : z ≤ x) (hx : x ≤ z+(t-s))
      (hm : 2*τ*t ≤ x ∧ x ≤ (1-2*τ)*t) :
      τ*s ≤ z ∧ z ≤ (1-τ)*s := by
    have hprod := mul_le_mul_of_nonneg_left hst ht
    constructor <;> nlinarith only [hm.1,hm.2,hprod,hd,hx,hz]
  have mx : ((X ∩ A).card : ℝ) ≤ X.card := Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have my : ((Y ∩ B).card : ℝ) ≤ Y.card := Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have hxy : (1-g)*s ≤ ((X ∩ A).card : ℝ) + (Y ∩ B).card := by
    change (1-g/2)*t ≤ _ at hnear
    have hmul := mul_le_mul_of_nonneg_left hst (show 0 ≤ 1-g/2 by linarith)
    nlinarith only [hmul, hnear, dx, dy, htn, mul_nonneg hg hs]
  have hold := hrect.2 (X ∩ A) Finset.inter_subset_right (Y ∩ B) Finset.inter_subset_right
    (hmid.imp (keep mx dx) (keep my dy)) hxy
  have hin : rectangleEdges R (X ∩ A) (Y ∩ B) ⊆ rectangleEdges R X Y := by
    intro z hz
    obtain ⟨hmem,hr⟩ := Finset.mem_filter.mp hz
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_inter.mp hu).1,(Finset.mem_inter.mp hv).1⟩,hr⟩
  have he := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hin)
  change b*s^2 ≤ _ at hold
  change b/2*t^2 ≤ _
  nlinarith only [hold, he, mul_le_mul_of_nonneg_left hsq hb0]

end
end DenseVTSpanning
