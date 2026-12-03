module

public import SL_RectangleRestriction

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {U V : Type*} [DecidableEq U] [DecidableEq V]

set_option maxHeartbeats 3000000 in
/-- Convert a balanced regular physical incidence relation and its cut lower
bound directly into the two-sided rectangle predicate used for free pools. -/
theorem twoSidedRectangle_of_regular_cuts (R : U → V → Prop) [DecidableRel R]
    (A : Finset U) (B : Finset V) (k : ℕ) (heq : A.card = B.card)
    (hrow : ∀ u ∈ A, (B.filter (R u)).card = k)
    (hcol : ∀ v ∈ B, (A.filter (fun u => R u v)).card = k)
    (c g b τ : ℝ) (hc : 0 ≤ c)
    (hcuts : ∀ L ⊆ A, ∀ T ⊆ B,
      c * ((min k (min (L.card + T.card) ((A \ L).card + (B \ T).card)) : ℕ) : ℝ) ≤
        (bipartiteBoundary R A B L T : ℝ))
    (hwindow : τ * (B.card : ℝ) ≤ k) (hgain : (k : ℝ)*g ≤ c*τ/2)
    (hmass : b*(B.card : ℝ) ≤ c*τ/4) :
    TwoSidedRectangle R A B g b τ := by
  refine ⟨heq,?_⟩
  intro X hx Y hy hmid hnear
  rw [heq] at hmid hnear ⊢
  have window (s t : ℕ) (hcard : t+s = B.card) (hlo : τ*(B.card : ℝ) ≤ s)
      (hhi : (s : ℝ) ≤ (1-τ)*B.card) :
      τ*(B.card : ℝ) ≤ ((min k (min s t) : ℕ) : ℝ) := by
    have hrem : (t:ℝ)+s = B.card := by exact_mod_cast hcard
    rw [Nat.cast_min, Nat.cast_min]
    exact le_min hwindow (le_min hlo (by linarith only [hrem,hhi]))
  have hb := middle_rectangle_mass R A B X Y hx hy k heq hrow hcol c τ g hc hcuts
    (hmid.imp (fun h => window X.card (A \ X).card
      ((Finset.card_sdiff_add_card_eq_card hx).trans heq) h.1 h.2)
      (fun h => window Y.card (B \ Y).card (Finset.card_sdiff_add_card_eq_card hy) h.1 h.2))
    hnear hgain
  have hbudget := mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg B.card : (0:ℝ) ≤ _)
  calc
    b*(B.card : ℝ)^2 = (b*B.card)*B.card := by ring
    _ ≤ (c*τ/4)*B.card := hbudget
    _ = c*τ*B.card/4 := by ring
    _ ≤ _ := hb

/-- Parameters for a balanced lifted class with side size m and internal
degree k. A bounded number of restrictions and samplings leave a nonempty
middle window. -/
def coreRectangleWindow (k m : ℕ) : ℝ := (k : ℝ)/(16*(m : ℝ))
def coreRectangleGain (k m : ℕ) : ℝ := coreRectangleWindow k m / 160
def coreRectangleMass (k m : ℕ) : ℝ := (coreRectangleWindow k m)^2 / 20

private theorem window_mul_side {k m : ℕ} (hm : 0 < m) :
    coreRectangleWindow k m * m = (k : ℝ)/16 := by
  unfold coreRectangleWindow
  have hn : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  field_simp
  <;> ring

/-- The positive mass has the same order as the square of the gain. These
inequalities also supply the parameter ordering for the finite matrix sampler. -/
theorem core_rectangle_parameter_bounds {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    0 < coreRectangleMass k m ∧
    coreRectangleMass k m ≤ coreRectangleGain k m ∧
    coreRectangleGain k m ≤ coreRectangleWindow k m ∧
    coreRectangleWindow k m ≤ 1/16 ∧
    coreRectangleMass k m = 1280*(coreRectangleGain k m)^2 := by
  have hm := hk.trans_le hkm
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hkmR : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
  let τ := coreRectangleWindow k m
  have ht : 0 < τ := by dsimp [τ,coreRectangleWindow]; positivity
  have hup : τ ≤ 1/16 := by
    change (k:ℝ)/(16*(m:ℝ)) ≤ 1/16
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hkmR]
  change 0 < τ^2/20 ∧ τ^2/20 ≤ τ/160 ∧ τ/160 ≤ τ ∧ τ ≤ 1/16 ∧ τ^2/20 = 1280*(τ/160)^2
  refine ⟨by positivity, ?_, by linarith, hup, by ring⟩
  nlinarith only [mul_le_mul_of_nonneg_right hup ht.le,ht.le]

/-- An ambient-strength cut on a regular core of degree k gives actual
quadratic rectangle density on its two named sides. The bound is uniform in
the number of blocks. -/
theorem core_twoSidedRectangle_of_cut (R : U → V → Prop) [DecidableRel R]
    (A : Finset U) (B : Finset V) (k d : ℕ) (hm : 0 < B.card) (hkd : k ≤ d)
    (heq : A.card = B.card)
    (hrow : ∀ u ∈ A, (B.filter (R u)).card = k)
    (hcol : ∀ v ∈ B, (A.filter (fun u => R u v)).card = k)
    (hcuts : ∀ L ⊆ A, ∀ T ⊆ B,
      ((d:ℝ)/80) * ((min k (min (L.card + T.card) ((A \ L).card + (B \ T).card)) : ℕ) : ℝ) ≤
        (bipartiteBoundary R A B L T : ℝ)) :
    TwoSidedRectangle R A B (coreRectangleGain k B.card) (coreRectangleMass k B.card)
      (coreRectangleWindow k B.card) := by
  let τ := coreRectangleWindow k B.card
  have ht : 0 ≤ τ := by dsimp [τ,coreRectangleWindow]; positivity
  have hmul : τ * B.card = (k : ℝ)/16 := window_mul_side hm
  have hkdR : (k : ℝ) ≤ d := Nat.cast_le.mpr hkd
  have hproduct := mul_le_mul_of_nonneg_right hkdR ht
  apply twoSidedRectangle_of_regular_cuts R A B k heq hrow hcol ((d:ℝ)/80) _ _ _
    (by positivity) hcuts
  · change τ * B.card ≤ k
    linarith only [hmul,Nat.cast_nonneg k (α := ℝ)]
  · change (k:ℝ)*(τ/160) ≤ _*τ/2
    linarith only [hproduct]
  · change (τ^2/20)*(B.card:ℝ) ≤ _*τ/4
    have he := congrArg (fun t : ℝ => τ * t) hmul
    change τ * (τ * (B.card : ℝ)) = τ * ((k:ℝ)/16) at he
    linarith only [he,hproduct]

end
end DenseVTSpanning
