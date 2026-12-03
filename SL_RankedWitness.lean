module

public import SL_RectangleWitness
public import SL_RectangleReconstruction

@[expose] public section

namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [LinearOrder V]

/-- Break tied scores by the fixed population order. -/
def rankKey (f : V → ℝ) (v : V) : ℝ ×ₗ V := toLex (f v,v)

def rankedPrefix (P : Finset V) (f : V → ℝ) (b : V) : Finset V :=
  P.filter (fun v => rankKey f v ≤ rankKey f b)

/-- A nonempty sample subset determines a boundary position. Cutting the
population ranking there gives its requested sample cardinality and minimizes
the score sum among all sample subsets of that cardinality. -/
theorem ranked_boundary (P W Y : Finset V) (hW : W ⊆ P) (hY : Y ⊆ W) (hy : 0 < Y.card)
    (f : V → ℝ) : ∃ b ∈ W,
      (W ∩ rankedPrefix P f b).card = Y.card ∧
      (∑ v ∈ W ∩ rankedPrefix P f b, f v) ≤ ∑ v ∈ Y, f v := by
  classical
  let k := rankKey f
  have hk : Function.Injective k := fun x y h => congrArg (fun z : ℝ ×ₗ V => (ofLex z).2) h
  let S := W.image k
  let e := S.orderIsoOfFin rfl
  have hw : Y.card ≤ S.card := by
    simpa [S, Finset.card_image_of_injective _ hk] using Finset.card_le_card hY
  let i : Fin S.card := ⟨Y.card-1, by omega⟩
  obtain ⟨b,hb,hkey⟩ := Finset.mem_image.mp (e i).property
  let Z := W ∩ rankedPrefix P f b
  have hz (a : V) : a ∈ Z ↔ a ∈ W ∧ k a ≤ k b := by
    simp only [Z, rankedPrefix, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hW h.1,h.2⟩⟩
  let E := fun j : Fin S.card => (e j).val
  have hE : Function.Injective E := fun _ _ h => e.injective (Subtype.ext h)
  have hmap : Z.image k = (Finset.Iic i).image E := by
    ext u
    constructor
    · intro hu
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
      have haz := hz a |>.mp ha
      let z : ↥S := ⟨k a, Finset.mem_image.mpr ⟨a,haz.1,rfl⟩⟩
      have hzi : z ≤ e i := by change k a ≤ (e i).val; exact haz.2.trans_eq hkey
      exact Finset.mem_image.mpr ⟨e.symm z, Finset.mem_Iic.mpr (by
        simpa only [e.symm_apply_apply] using e.symm.monotone hzi),
        congrArg Subtype.val (e.apply_symm_apply z)⟩
    · intro hu
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (e j).property
      have hkba : k a ≤ k b := by
        rw [he,hkey]
        exact e.monotone (Finset.mem_Iic.mp hj)
      exact Finset.mem_image.mpr ⟨a,(hz a).mpr ⟨ha,hkba⟩,he⟩
  have hcard : Z.card = Y.card := by
    have h := congrArg Finset.card hmap
    rw [Finset.card_image_of_injective _ hk, Finset.card_image_of_injective _ hE, Fin.card_Iic] at h
    change Z.card = (Y.card-1)+1 at h
    omega
  have hdiff : (Z \ Y).card = (Y \ Z).card := by
    have ha := Finset.card_sdiff_add_card_inter Z Y
    have hh := Finset.card_sdiff_add_card_inter Y Z
    rw [Finset.inter_comm Y Z] at hh
    omega
  have hlow : (∑ a ∈ Z \ Y, f a) ≤ ((Z \ Y).card : ℝ) * f b := by
    calc
      _ ≤ ∑ _a ∈ Z \ Y, f b := Finset.sum_le_sum (fun a h =>
        Prod.Lex.monotone_fst _ _ ((hz a).mp (Finset.mem_sdiff.mp h).1).2)
      _ = _ := by simp [nsmul_eq_mul]
  have hhigh : ((Y \ Z).card : ℝ) * f b ≤ ∑ a ∈ Y \ Z, f a := by
    calc
      _ = ∑ _a ∈ Y \ Z, f b := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨hay,han⟩ := Finset.mem_sdiff.mp ha
        have hlt : k b < k a := lt_of_not_ge (fun h => han ((hz a).mpr ⟨hY hay,h⟩))
        exact Prod.Lex.monotone_fst _ _ hlt.le
  have hs (A B : Finset V) : (∑ a ∈ A \ B, f a) + ∑ a ∈ A ∩ B, f a = ∑ a ∈ A, f a := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  refine ⟨b,hb,hcard,?_⟩
  change (∑ v ∈ Z, f v) ≤ ∑ v ∈ Y, f v
  rw [← hs Z Y, ← hs Y Z, Finset.inter_comm Y Z]
  rw [hdiff] at hlow
  exact add_le_add (hlow.trans hhigh) le_rfl

/-- One actual witness tuple from X supplies a population-ranking boundary
for each nonempty candidate Y, simultaneously realizing the mass estimate. -/
theorem sampled_witness_and_boundary (D : V → V → ℝ) (P W X : Finset V)
    (hW : W ⊆ P) (hX : X ⊆ W) (hx : 0 < X.card) (q : ℕ) (hq : 0 < q)
    (h0 : ∀ x ∈ X, ∀ y, 0 ≤ D x y) (h1 : ∀ x ∈ X, ∀ y, D x y ≤ 1) :
    ∃ t : Fin q → ↥X, ∀ Y ⊆ W, 0 < Y.card → ∃ b ∈ W,
      let f := witnessSampleMean (fun x : ↥X => D x.val) t
      (W ∩ rankedPrefix P f b).card = Y.card ∧
      weightedRectangle D X (W ∩ rankedPrefix P f b) / (W.card : ℝ)^2 ≤
        4*(weightedRectangle D X Y / (W.card : ℝ)^2)+4/q := by
  classical
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hx
  letI : Nonempty ↥X := ⟨⟨u,hu⟩⟩
  let d (x : ↥X) := D x.val
  obtain ⟨t,ht⟩ := weighted_rectangle_witness d W (fun x y => h0 x.val x.property y)
    (fun x y => h1 x.val x.property y) q hq
  let f := witnessSampleMean d t
  have hmean (y : V) : witnessColumnMean d y = rectangleColumnMean D X y := by
    unfold witnessColumnMean rectangleColumnMean
    rw [Fintype.card_coe, ← Finset.sum_coe_sort X (fun x => D x y)]
  refine ⟨t, ?_⟩
  intro Y hY hy
  obtain ⟨b,hb,hcard,horder⟩ := ranked_boundary P W Y hW hY hy f
  refine ⟨b,hb,hcard,?_⟩
  apply witness_ranked_rectangle_bound D W X Y _ hX hY Finset.inter_subset_left hx
    q (Nat.cast_pos.mpr hq) f horder
  simpa only [hmean, f, add_comm, max_comm] using ht

/-- Uniform comparisons for tuples and their two boundary vertices imply all
tested sampled rectangles at once. The tested pair supplies no extra data
to these comparisons. The same ordered sample serves both coordinates. -/
theorem weighted_sample_rectangles_of_fixed_comparisons
    (D : V → V → ℝ) (P W : Finset V) (hW : W ⊆ P)
    (h0 : ∀ x y, 0 ≤ D x y) (h1 : ∀ x y, D x y ≤ 1)
    (g β τ : ℝ) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (q : ℕ) (hq : 0 < q) (hcost : 16/(q : ℝ) ≤ β/16)
    (hsource : WeightedRectangleTest D P g β τ)
    (hfixed : ∀ (t : Fin q → V), (∀ i, t i ∈ W) → ∀ b ∈ W, ∀ a ∈ W,
      let B := rankedPrefix P (witnessSampleMean D t) b
      let u := rectangleRowMean D B P.card
      let A := rankedPrefix P u a
      |(A.card : ℝ)/P.card - ((W ∩ A).card : ℝ)/W.card| ≤ g/8 ∧
      |(B.card : ℝ)/P.card - ((W ∩ B).card : ℝ)/W.card| ≤ g/8 ∧
      (∀ x ∈ W, u x ≤ 2*(∑ y ∈ B ∩ W, D x y)/W.card + β/64) ∧
      weightedRectangle D A B / (P.card : ℝ)^2 ≤
        2*(∑ x ∈ A ∩ W, u x)/W.card + β/64) :
    WeightedRectangleTest D W (g/2) (β/64) (2*τ) := by
  classical
  intro X hX Y hY hlo hhi hnear
  have hx : 0 < X.card := by
    by_contra! h
    have hz : X.card = 0 := by omega
    rw [hz, Nat.cast_zero, zero_div] at hlo
    linarith
  have hy : 0 < Y.card := by
    by_contra! h
    have hz : Y.card = 0 := by omega
    rw [hz, Nat.cast_zero, zero_div, add_zero] at hnear
    linarith
  obtain ⟨x,hxmem⟩ := Finset.card_pos.mp hx
  letI : Nonempty ↥X := ⟨⟨x,hxmem⟩⟩
  let d (x : ↥X) := D x.val
  obtain ⟨t,ht⟩ := weighted_rectangle_witness d W (fun x y => h0 x.val y)
    (fun x y => h1 x.val y) q hq
  let actual (i : Fin q) : V := (t i).val
  let f := witnessSampleMean D actual
  have hmean (y : V) : witnessColumnMean d y = rectangleColumnMean D X y := by
    unfold witnessColumnMean rectangleColumnMean
    rw [Fintype.card_coe, ← Finset.sum_coe_sort X (fun x => D x y)]
  have herr : (∑ y ∈ W, (max 0 (rectangleColumnMean D X y - 2*f y) +
      max 0 (f y - 2*rectangleColumnMean D X y))) ≤ 2*(W.card : ℝ)/q := by
    change (∑ y ∈ W, (max 0 (rectangleColumnMean D X y - 2*witnessSampleMean d t y) +
      max 0 (witnessSampleMean d t y - 2*rectangleColumnMean D X y))) ≤ _
    simpa only [hmean, max_comm, add_comm] using ht
  obtain ⟨b,hbw,hbc,hbo⟩ := ranked_boundary P W Y hW hY hy f
  let B := rankedPrefix P f b
  let u := rectangleRowMean D B P.card
  obtain ⟨a,haw,hac,hao⟩ := ranked_boundary P W X hW hX hx u
  let A := rankedPrefix P u a
  obtain ⟨hsizeA,hsizeB,hrow,hpop⟩ := hfixed actual (fun i => hX (t i).property) b hbw a haw
  change |(A.card : ℝ)/P.card - ((W ∩ A).card : ℝ)/W.card| ≤ g/8 at hsizeA
  change |(B.card : ℝ)/P.card - ((W ∩ B).card : ℝ)/W.card| ≤ g/8 at hsizeB
  change (W ∩ A).card = X.card at hac
  change (W ∩ B).card = Y.card at hbc
  rw [hac] at hsizeA
  rw [hbc] at hsizeB
  refine reconstruct_sampled_rectangle D P W X Y A B (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hX hY hx g β τ q (hb.le.trans hbg) hgt hb
    (Nat.cast_pos.mpr hq) hcost hsource hlo hhi hnear hsizeA hsizeB f ?_ herr ?_
    (fun z hz => hrow z (hX hz)) hpop
  · simpa only [Finset.inter_comm B W] using hbo
  · simpa only [Finset.inter_comm A W] using hao

end
end DenseVTSpanning
