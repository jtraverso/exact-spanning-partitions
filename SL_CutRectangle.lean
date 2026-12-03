module

public import Mathlib

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators

variable {U V : Type*} [DecidableEq U] [DecidableEq V]
variable (R : U → V → Prop) [DecidableRel R]

/-- Physical incidences in a rectangle, represented by their left and right ends. -/
def rectangleEdges (A : Finset U) (B : Finset V) : Finset (U × V) :=
  (A.product B).filter (fun z => R z.1 z.2)

/-- The boundary of the vertex set with left part L and right part T.
The unique left-to-right representation counts each crossing edge once. -/
def bipartiteBoundary (A : Finset U) (B : Finset V) (L : Finset U) (T : Finset V) : ℕ :=
  ((A.product B).filter (fun z => R z.1 z.2 ∧
    ((z.1 ∈ L ∧ z.2 ∉ T) ∨ (z.1 ∉ L ∧ z.2 ∈ T)))).card

theorem boundary_eq_two_rectangles (A : Finset U) (B : Finset V)
    (X : Finset U) (Y : Finset V) (hX : X ⊆ A) (hY : Y ⊆ B) :
    bipartiteBoundary R A B X (B \ Y) =
      (rectangleEdges R X Y).card + (rectangleEdges R (A \ X) (B \ Y)).card := by
  unfold bipartiteBoundary
  have hpartition :
      (A.product B).filter (fun z => R z.1 z.2 ∧
        ((z.1 ∈ X ∧ z.2 ∉ B \ Y) ∨ (z.1 ∉ X ∧ z.2 ∈ B \ Y))) =
        rectangleEdges R X Y ∪ rectangleEdges R (A \ X) (B \ Y) := by
    ext ⟨a,b⟩
    have ha : a ∈ X → a ∈ A := fun h => hX h
    have hb : b ∈ Y → b ∈ B := fun h => hY h
    have memprod (L : Finset U) (T : Finset V) : (a,b) ∈ L.product T ↔
        a ∈ L ∧ b ∈ T := Finset.mem_product
    simp only [rectangleEdges, Finset.mem_union, Finset.mem_filter, memprod, Finset.mem_sdiff]
    tauto
  have hdis : Disjoint (rectangleEdges R X Y) (rectangleEdges R (A \ X) (B \ Y)) := by
    rw [Finset.disjoint_left]
    intro z hz hw
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  rw [hpartition, Finset.card_union_of_disjoint hdis]

private theorem rectangle_rows (A : Finset U) (B : Finset V) :
    (rectangleEdges R A B).card = ∑ a ∈ A, (B.filter (R a)).card := by
  simp only [rectangleEdges, Finset.card_filter]
  exact Finset.sum_product A B (fun z : U × V => if R z.1 z.2 then (1 : ℕ) else 0)

private theorem rectangle_cols (A : Finset U) (B : Finset V) :
    (rectangleEdges R A B).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  rw [rectangle_rows]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Exact identity for a regular bipartite relation on equal finite sides. -/
theorem regular_rectangle_balance (A : Finset U) (B : Finset V)
    (X : Finset U) (Y : Finset V) (hX : X ⊆ A) (hY : Y ⊆ B) (d : ℕ)
    (hequal : A.card = B.card)
    (hrow : ∀ a ∈ A, (B.filter (R a)).card = d)
    (hcol : ∀ b ∈ B, (A.filter (fun a => R a b)).card = d) :
    2 * (rectangleEdges R X Y).card + d * B.card =
      bipartiteBoundary R A B X (B \ Y) + d * (X.card + Y.card) := by
  have hx : (rectangleEdges R (A \ X) Y).card + (rectangleEdges R X Y).card =
      (rectangleEdges R A Y).card := by
    simp only [rectangle_rows]
    exact Finset.sum_sdiff hX
  have hy : (rectangleEdges R (A \ X) (B \ Y)).card + (rectangleEdges R (A \ X) Y).card =
      (rectangleEdges R (A \ X) B).card := by
    simp only [rectangle_cols]
    exact Finset.sum_sdiff hY
  have hrow' : (rectangleEdges R (A \ X) B).card = d * (A \ X).card := by
    rw [rectangle_rows]
    calc
      _ = ∑ _a ∈ A \ X, d := Finset.sum_congr rfl
        (fun a ha => hrow a (Finset.mem_sdiff.mp ha).1)
      _ = _ := by simp [Nat.mul_comm]
  have hcol' : (rectangleEdges R A Y).card = d * Y.card := by
    rw [rectangle_cols]
    calc
      _ = ∑ _b ∈ Y, d := Finset.sum_congr rfl (fun b hb => hcol b (hY hb))
      _ = _ := by simp [Nat.mul_comm]
  have hside := congrArg (fun k : ℕ => d * k) (Finset.card_sdiff_add_card_eq_card hX)
  change d * ((A \ X).card + X.card) = d * A.card at hside
  rw [Nat.mul_add, hequal] at hside
  rw [boundary_eq_two_rectangles R A B X Y hX hY, Nat.mul_add]
  omega

/-- A truncated cut bound gives rectangle mass for nearly complementary sizes.
Only the shortfall of the sum of the two sizes incurs a degree loss. -/
theorem rectangle_lower_of_truncated_cuts (A : Finset U) (B : Finset V)
    (X : Finset U) (Y : Finset V) (hX : X ⊆ A) (hY : Y ⊆ B) (d : ℕ)
    (hequal : A.card = B.card)
    (hrow : ∀ a ∈ A, (B.filter (R a)).card = d)
    (hcol : ∀ b ∈ B, (A.filter (fun a => R a b)).card = d)
    (c loss : ℝ) (hc : 0 ≤ c)
    (hcuts : ∀ L ⊆ A, ∀ T ⊆ B,
      c * ((min d (min (L.card + T.card) ((A \ L).card + (B \ T).card)) : ℕ) : ℝ) ≤
        (bipartiteBoundary R A B L T : ℝ))
    (hnear : (B.card : ℝ) ≤ X.card + (Y.card : ℝ) + loss) :
    c * ((min d (min X.card Y.card) : ℕ) : ℝ) - (d : ℝ) * loss ≤
      2 * ((rectangleEdges R X Y).card : ℝ) := by
  have hh := hcuts X hX (B \ Y) (Finset.sdiff_subset)
  have hback : B \ (B \ Y) = Y := by
    ext b
    have hb : b ∈ Y → b ∈ B := fun h => hY h
    simp only [Finset.mem_sdiff]
    tauto
  rw [hback] at hh
  have hmin : min d (min X.card Y.card) ≤
      min d (min (X.card + (B \ Y).card) ((A \ X).card + Y.card)) := by omega
  have hbound : c * ((min d (min X.card Y.card) : ℕ) : ℝ) ≤
      (bipartiteBoundary R A B X (B \ Y) : ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmin) hc).trans hh
  have heq : 2 * ((rectangleEdges R X Y).card : ℝ) + (d : ℝ) * B.card =
      (bipartiteBoundary R A B X (B \ Y) : ℝ) + (d : ℝ) * (X.card + (Y.card : ℝ)) := by
    exact_mod_cast regular_rectangle_balance R A B X Y hX hY d hequal hrow hcol
  have hcharge := mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  linarith only [hbound, heq, hcharge]

/-- A rectangle with nearly complementary side sizes has positive mass if
either one of its coordinates and its complement are both in the middle range. -/
theorem middle_rectangle_mass (A : Finset U) (B : Finset V)
    (X : Finset U) (Y : Finset V) (hX : X ⊆ A) (hY : Y ⊆ B) (d : ℕ)
    (hequal : A.card = B.card)
    (hrow : ∀ a ∈ A, (B.filter (R a)).card = d)
    (hcol : ∀ b ∈ B, (A.filter (fun a => R a b)).card = d)
    (c τ g : ℝ) (hc : 0 ≤ c)
    (hcuts : ∀ L ⊆ A, ∀ T ⊆ B,
      c * ((min d (min (L.card + T.card) ((A \ L).card + (B \ T).card)) : ℕ) : ℝ) ≤
        (bipartiteBoundary R A B L T : ℝ))
    (hmiddle : τ * (B.card : ℝ) ≤ ((min d (min X.card (A \ X).card) : ℕ) : ℝ) ∨
      τ * (B.card : ℝ) ≤ ((min d (min Y.card (B \ Y).card) : ℕ) : ℝ))
    (hnear : (1 - g) * (B.card : ℝ) ≤ (X.card : ℝ) + Y.card)
    (hsmall : (d : ℝ) * g ≤ c * τ / 2) :
    c * τ * (B.card : ℝ) / 4 ≤ ((rectangleEdges R X Y).card : ℝ) := by
  have hh := hcuts X hX (B \ Y) Finset.sdiff_subset
  have hback : B \ (B \ Y) = Y := by
    ext b
    have hb : b ∈ Y → b ∈ B := fun h => hY h
    simp only [Finset.mem_sdiff]
    tauto
  rw [hback] at hh
  have htrunc : τ * (B.card : ℝ) ≤
      ((min d (min (X.card + (B \ Y).card) ((A \ X).card + Y.card)) : ℕ) : ℝ) := by
    rcases hmiddle with hx | hy
    · exact hx.trans (Nat.cast_le.mpr (by omega))
    · exact hy.trans (Nat.cast_le.mpr (by omega))
  have hbound := (mul_le_mul_of_nonneg_left htrunc hc).trans hh
  have heq : 2 * ((rectangleEdges R X Y).card : ℝ) + (d : ℝ) * B.card =
      (bipartiteBoundary R A B X (B \ Y) : ℝ) + (d : ℝ) * (X.card + (Y.card : ℝ)) := by
    exact_mod_cast regular_rectangle_balance R A B X Y hX hY d hequal hrow hcol
  have hnear' := mul_le_mul_of_nonneg_left hnear (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  have hsmall' := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg B.card : (0:ℝ) ≤ _)
  linarith only [heq, hbound, hnear', hsmall']

end DenseVTSpanning
