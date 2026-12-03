module

public import SL_CutRectangle

@[expose] public section

/-! Stability of two-sided rectangle mass under restriction and row faults. -/

namespace DenseVTSpanning

open scoped Classical BigOperators

noncomputable section

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

/-- A rectangle is tested whenever either coordinate is in the middle window
and the two cardinalities meet the near-complementarity bound. -/
def TwoSidedRectangle (R : U → V → Prop) [DecidableRel R]
    (A : Finset U) (B : Finset V) (g b τ : ℝ) : Prop :=
  A.card = B.card ∧ ∀ X ⊆ A, ∀ Y ⊆ B,
    ((τ * (A.card : ℝ) ≤ X.card ∧ (X.card : ℝ) ≤ (1-τ) * A.card) ∨
     (τ * (A.card : ℝ) ≤ Y.card ∧ (Y.card : ℝ) ≤ (1-τ) * A.card)) →
    (1-g) * (A.card : ℝ) ≤ X.card + (Y.card : ℝ) →
    b * (A.card : ℝ)^2 ≤ ((rectangleEdges R X Y).card : ℝ)

/-- A row may omit one distinguished column in addition to its edge faults. -/
def survivingRectangleRelation (R fault : U → V → Prop) (diagonal : U → Option V)
    (u : U) (v : V) : Prop := R u v ∧ ¬ fault u v ∧ v ∉ (diagonal u).toFinset

private theorem rows_eq (R : U → V → Prop) [DecidableRel R] (A : Finset U) (B : Finset V) :
    (rectangleEdges R A B).card = ∑ u ∈ A, (B.filter (R u)).card := by
  simp only [rectangleEdges, Finset.card_filter]
  exact Finset.sum_product A B (fun z : U × V => if R z.1 z.2 then (1 : ℕ) else 0)

/-- Count all deleted edges in the tested rectangle row by row. -/
theorem rectangle_row_fault_bound (R fault : U → V → Prop) [DecidableRel R]
    (diagonal : U → Option V) (B : Finset V) (X : Finset U) (Y : Finset V)
    (hY : Y ⊆ B) (j : ℕ)
    (hf : ∀ u ∈ X, (B.filter (fun v => R u v ∧ fault u v)).card ≤ j) :
    (rectangleEdges R X Y).card ≤
      (rectangleEdges (survivingRectangleRelation R fault diagonal) X Y).card + X.card * (j+1) := by
  let live := survivingRectangleRelation R fault diagonal
  have hrow (u : U) (hu : u ∈ X) :
      (Y.filter (R u)).card ≤ (Y.filter (live u)).card + (j+1) := by
    let removed := B.filter (fun v => R u v ∧ fault u v)
    let d := (diagonal u).toFinset
    have hd : d.card ≤ 1 := by dsimp [d]; cases diagonal u <;> simp
    have hcover : Y.filter (R u) ⊆ (Y.filter (live u) ∪ removed) ∪ d := by
      intro v hv
      obtain ⟨hy, hr⟩ := Finset.mem_filter.mp hv
      by_cases hvd : v ∈ d
      · exact Finset.mem_union_right _ hvd
      by_cases hvf : fault u v
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hY hy, hr, hvf⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hy, hr, hvf, hvd⟩))
    have h₁ := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h₂ := Finset.card_union_le (Y.filter (live u)) removed
    have h₃ : removed.card ≤ j := hf u hu
    omega
  calc
    _ = ∑ u ∈ X, (Y.filter (R u)).card := rows_eq R X Y
    _ ≤ ∑ u ∈ X, ((Y.filter (live u)).card + (j+1)) := Finset.sum_le_sum hrow
    _ = _ := by
      rw [Finset.sum_add_distrib, rows_eq (survivingRectangleRelation R fault diagonal)]
      simp [live, nsmul_eq_mul]

/-- Independent restrictions on equal-size sides preserve the middle window,
near-complementarity and half of the original rectangle density. -/
theorem rectangle_restrict_faults (R fault : U → V → Prop) [DecidableRel R]
    (diagonal : U → Option V) (A : Finset U) (B : Finset V)
    (A' : Finset U) (B' : Finset V) (ha : A' ⊆ A) (hb : B' ⊆ B)
    (heq : A'.card = B'.card) (g b τ : ℝ)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb0 : 0 ≤ b) (ht : 0 ≤ τ) (ht1 : τ ≤ 1/4)
    (hkeep : (1-g/4) * (A.card : ℝ) ≤ A'.card)
    (j : ℕ) (hf : ∀ u ∈ A', (B'.filter (fun v => R u v ∧ fault u v)).card ≤ j)
    (hcost : ((j:ℝ)+1) * (A.card : ℝ) ≤ b * (A.card : ℝ)^2 / 2)
    (hrect : TwoSidedRectangle R A B g b τ) :
    TwoSidedRectangle (survivingRectangleRelation R fault diagonal) A' B' (g/2) (b/2) (2*τ) := by
  have hm : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hm' : (0 : ℝ) ≤ A'.card := Nat.cast_nonneg _
  have hle : (A'.card : ℝ) ≤ A.card := Nat.cast_le.mpr (Finset.card_le_card ha)
  have hhalf : (A.card : ℝ) ≤ 2 * A'.card := by
    nlinarith only [hkeep, mul_nonneg (sub_nonneg.mpr hg1) hm, hm]
  have hlo : τ * (A.card : ℝ) ≤ (2*τ) * A'.card := by
    linarith only [mul_le_mul_of_nonneg_left hhalf ht]
  have hup : (1-2*τ) * (A'.card : ℝ) ≤ (1-τ) * A.card := by
    have hn : 0 ≤ 1-2*τ := by linarith
    have h₁ := mul_le_mul_of_nonneg_left hle hn
    have h₂ := mul_nonneg ht hm
    linarith only [h₁, h₂]
  have hnear : (1-g) * (A.card : ℝ) ≤ (1-g/2) * A'.card := by
    nlinarith only [hkeep, mul_le_mul_of_nonneg_left hle hg, mul_nonneg hg hm]
  refine ⟨heq, ?_⟩
  intro X hX Y hY hmid hxy
  have hmiddle {t : ℝ} (hh : (2*τ) * A'.card ≤ t ∧ t ≤ (1-2*τ) * A'.card) :
      τ * A.card ≤ t ∧ t ≤ (1-τ) * A.card := ⟨hlo.trans hh.1, hh.2.trans hup⟩
  have horig := hrect.2 X (hX.trans ha) Y (hY.trans hb) (hmid.imp hmiddle hmiddle) (hnear.trans hxy)
  have hnat := rectangle_row_fault_bound R fault diagonal B' X Y hY j (fun u hu => hf u (hX hu))
  have hXle : X.card ≤ A.card := Finset.card_le_card (hX.trans ha)
  have hnat' := hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (j+1) hXle) _)
  have hreal : ((rectangleEdges R X Y).card : ℝ) ≤
      (rectangleEdges (survivingRectangleRelation R fault diagonal) X Y).card +
        (A.card : ℝ) * ((j:ℝ)+1) := by exact_mod_cast hnat'
  have hsquare := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm' hle 2) hb0
  linarith only [horig, hreal, hcost, hsquare]

/-- Pull the row and column incidences back through independent injections.
The row and column embeddings may act on entirely different vertex types. -/
theorem rectangle_pullback {U' V' : Type*} [DecidableEq U'] [DecidableEq V']
    (R : U → V → Prop) [DecidableRel R] (e : U' ↪ U) (f : V' ↪ V)
    (A : Finset U') (B : Finset V') (g b τ : ℝ)
    (h : TwoSidedRectangle R (A.map e) (B.map f) g b τ) :
    TwoSidedRectangle (fun u v => R (e u) (f v)) A B g b τ := by
  refine ⟨by simpa only [Finset.card_map] using h.1, ?_⟩
  intro X hX Y hY htest hnear
  have hh := h.2 (X.map e) (Finset.map_subset_map.mpr hX) (Y.map f)
    (Finset.map_subset_map.mpr hY) (by simpa only [Finset.card_map] using htest)
    (by simpa only [Finset.card_map] using hnear)
  have hcount : (rectangleEdges R (X.map e) (Y.map f)).card =
      (rectangleEdges (fun u v => R (e u) (f v)) X Y).card := by
    rw [rows_eq, rows_eq, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Finset.filter_map, Finset.card_map] <;> rfl
  simpa only [Finset.card_map, hcount] using hh

end

end DenseVTSpanning
