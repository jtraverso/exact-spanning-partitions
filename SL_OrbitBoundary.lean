module

public import SL_RectangleRestriction

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]

private theorem cutRows (R : V → V → Prop) [DecidableRel R] (S T : Finset V) :
    (rectangleEdges R S T).card = ∑ u ∈ S, (T.filter (R u)).card := by
  simp only [rectangleEdges, Finset.card_filter]
  exact Finset.sum_product S T (fun z : V × V => if R z.1 z.2 then (1 : ℕ) else 0)

private theorem cutTranspose (R : V → V → Prop) [DecidableRel R]
    (hsym : ∀ u v, R u v → R v u) (S T : Finset V) :
    (rectangleEdges R S T).card = (rectangleEdges R T S).card := by
  apply Finset.card_bij (fun z _ => (z.2,z.1))
  · intro z hz
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hS,hT⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT,hS⟩, hsym _ _ he⟩
  · intro x _ y _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro z hz
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hT,hS⟩ := Finset.mem_product.mp hp
    exact ⟨(z.2,z.1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hS,hT⟩, hsym _ _ he⟩, rfl⟩

private theorem cut_row_budget (R : V → V → Prop) [DecidableRel R]
    (B S T : Finset V) (hB : B ⊆ S ∪ T) (u : V) :
    (B.filter (R u)).card ≤ S.card + (T.filter (R u)).card := by
  have h : B.filter (R u) ⊆ S ∪ T.filter (R u) := by
    intro v hv
    obtain ⟨hvB,he⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_union.mp (hB hvB) with hS | hT
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hT,he⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

/-- The number of vertices incident with at least t boundary edges on the given
side, times t, is at most the whole boundary. -/
theorem exposed_side_charge (R : V → V → Prop) [DecidableRel R]
    (S T : Finset V) (t : ℝ) :
    t * ((S.filter (fun u => t ≤ ((T.filter (R u)).card : ℝ))).card : ℝ) ≤
      ((rectangleEdges R S T).card : ℝ) := by
  classical
  let X := S.filter (fun u => t ≤ ((T.filter (R u)).card : ℝ))
  have hXS : X ⊆ S := Finset.filter_subset _ _
  rw [cutRows, Nat.cast_sum]
  calc
    _ = ∑ _u ∈ X, t := by simp [X, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ X, ((T.filter (R u)).card : ℝ) :=
      Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hXS (fun _ _ _ => Nat.cast_nonneg _)

/-- Below d²/80 edges, the two sides together have fewer than d/4 vertices
with at least d/10 incident crossing edges. -/
theorem exposed_vertices_lt_quarter (R : V → V → Prop) [DecidableRel R]
    (hsym : ∀ u v, R u v → R v u) (S T : Finset V) {d : ℝ} (hd : 0 < d)
    (hcut : ((rectangleEdges R S T).card : ℝ) < d^2/80) :
    ((S.filter (fun u => d/10 ≤ ((T.filter (R u)).card : ℝ)) ∪
      T.filter (fun v => d/10 ≤ ((S.filter (R v)).card : ℝ))).card : ℝ) < d/4 := by
  let X := S.filter (fun u => d/10 ≤ ((T.filter (R u)).card : ℝ))
  let Y := T.filter (fun v => d/10 ≤ ((S.filter (R v)).card : ℝ))
  have hx := exposed_side_charge R S T (d/10)
  have hy := exposed_side_charge R T S (d/10)
  rw [← cutTranspose R hsym S T] at hy
  change d/10 * (X.card : ℝ) ≤ _ at hx
  change d/10 * (Y.card : ℝ) ≤ _ at hy
  have hXY : ((X ∪ Y).card : ℝ) ≤ (X.card : ℝ) + Y.card := by
    exact_mod_cast Finset.card_union_le X Y
  change ((X ∪ Y).card : ℝ) < d / 4
  by_contra! hn
  nlinarith only [hx,hy,hcut,mul_le_mul_of_nonneg_left (hn.trans hXY) hd.le]

/-- Crossing a cut while avoiding X yields an actual crossing edge whose
two endpoints avoid X. -/
theorem crossing_edge_avoiding (R : V → V → Prop) (B S T X : Finset V)
    (hB : B ⊆ S ∪ T) (hdis : Disjoint S T)
    (u v : V) (hu : u ∈ S) (huX : u ∉ X) (hv : v ∈ T)
    (hpath : Relation.ReflTransGen (fun a b => b ∈ B \ X ∧ R a b) u v) :
    ∃ a ∈ S, ∃ b ∈ T, a ∉ X ∧ b ∉ X ∧ R a b := by
  by_contra hnone
  have inv : ∀ z, Relation.ReflTransGen (fun a b => b ∈ B \ X ∧ R a b) u z →
      z ∈ S ∧ z ∉ X := by
    intro z hz
    induction hz with
    | refl => exact ⟨hu,huX⟩
    | @tail a b _ step ih =>
      obtain ⟨hbB,hbX⟩ := Finset.mem_sdiff.mp step.1
      rcases Finset.mem_union.mp (hB hbB) with hb | hb
      · exact ⟨hb,hbX⟩
      · exact False.elim (hnone ⟨a,ih.1,b,hb,ih.2,hbX,step.2⟩)
  exact Finset.disjoint_left.mp hdis (inv v hpath).1 hv

/-- In a cover block of minimum degree at least 3d/4, the small-side bound
follows directly by counting the missing internal neighbours. -/
theorem small_side_cut_bound (R : V → V → Prop) [DecidableRel R]
    (B S T : Finset V) (hB : B ⊆ S ∪ T) {d : ℝ}
    (hsmall : (S.card : ℝ) ≤ d/2)
    (hdeg : ∀ u ∈ S, 3*d/4 ≤ ((B.filter (R u)).card : ℝ)) :
    d*(S.card : ℝ)/4 ≤ ((rectangleEdges R S T).card : ℝ) := by
  have hrow (u : V) (hu : u ∈ S) : d/4 ≤ ((T.filter (R u)).card : ℝ) := by
    have hz : ((B.filter (R u)).card : ℝ) ≤ (S.card : ℝ) + (T.filter (R u)).card := by
      exact_mod_cast cut_row_budget R B S T hB u
    linarith only [hz,hdeg u hu,hsmall]
  rw [cutRows, Nat.cast_sum]
  calc
    _ = ∑ _u ∈ S, d/4 := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hrow

/-- If an orbit edge crosses a cut with both endpoints lightly exposed, an
expanding seed copy containing its endpoints certifies the quadratic bound. -/
theorem cut_bound_of_crossing_seed (R : V → V → Prop) [DecidableRel R]
    (H S T : Finset V) (hH : H ⊆ S ∪ T)
    (u v : V) (hu : u ∈ H) (hv : v ∈ H) {d : ℝ} (hd : 0 ≤ d)
    (dmin : ∀ x ∈ H, d/2 < ((H.filter (R x)).card : ℝ))
    (loU : ((T.filter (R u)).card : ℝ) < d/10)
    (loV : ((S.filter (R v)).card : ℝ) < d/10)
    (hex : min (d * ((min (H ∩ S).card (H ∩ T).card : ℕ) : ℝ) / 10) (d^2/80) ≤
      ((rectangleEdges R (H ∩ S) (H ∩ T)).card : ℝ)) :
    d^2/80 ≤ ((rectangleEdges R S T).card : ℝ) := by
  have hcover : H ⊆ (H ∩ S) ∪ T := by
    intro x hx
    rcases Finset.mem_union.mp (hH hx) with hs | ht
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,hs⟩)
    · exact Finset.mem_union_right _ ht
  have hcover' : H ⊆ (H ∩ T) ∪ S := by
    intro x hx
    rcases Finset.mem_union.mp (hH hx) with hs | ht
    · exact Finset.mem_union_right _ hs
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,ht⟩)
  have ha : ((H.filter (R u)).card : ℝ) ≤ ((H ∩ S).card : ℝ) + (T.filter (R u)).card := by
    exact_mod_cast cut_row_budget R H (H ∩ S) T hcover u
  have hb : ((H.filter (R v)).card : ℝ) ≤ ((H ∩ T).card : ℝ) + (S.filter (R v)).card := by
    exact_mod_cast cut_row_budget R H (H ∩ T) S hcover' v
  have hminor : 2*d/5 ≤ ((min (H ∩ S).card (H ∩ T).card : ℕ) : ℝ) := by
    rw [Nat.cast_min]; apply le_min <;> linarith [dmin u hu,dmin v hv]
  have hscale : d^2/80 ≤ d * ((min (H ∩ S).card (H ∩ T).card : ℕ) : ℝ)/10 := by
    nlinarith only [mul_le_mul_of_nonneg_left hminor hd, sq_nonneg d]
  have hsub : rectangleEdges R (H ∩ S) (H ∩ T) ⊆ rectangleEdges R S T := by
    intro z hz
    obtain ⟨hpair,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hS,hT⟩ := Finset.mem_product.mp hpair
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_inter.mp hS).2,(Finset.mem_inter.mp hT).2⟩,he⟩
  exact ((le_min hscale (le_refl _)).trans hex).trans (by exact_mod_cast Finset.card_le_card hsub)

/-- A separator inequality for a single block. Both surviving cut sides
must be nonempty; all crossing edges between them have been removed by X. -/
def BlockSeparatorBound (R : V → V → Prop) (B : Finset V) (k : ℝ) : Prop :=
  ∀ S T X : Finset V, S ∪ T = B → Disjoint S T →
    (S \ X).Nonempty → (T \ X).Nonempty →
    (∀ u ∈ S \ X, ∀ v ∈ T \ X, ¬ R u v) → k ≤ 2 * (X.card : ℝ)

/-- All cuts of an orbit block have the CHS profile. The graph inputs are the
retained degree, the separator estimate, and a dense expanding seed copy
over every edge. -/
theorem orbit_cut_profile (R : V → V → Prop) [DecidableRel R]
    (hsym : ∀ u v, R u v → R v u) (B : Finset V) {d k : ℝ}
    (hd : 0 < d) (hk : 3*d/4 ≤ k)
    (hdeg : ∀ u ∈ B, k ≤ ((B.filter (R u)).card : ℝ))
    (hsep : BlockSeparatorBound R B k)
    (hcopy : ∀ u ∈ B, ∀ v ∈ B, R u v →
      ∃ H : Finset V, H ⊆ B ∧ u ∈ H ∧ v ∈ H ∧
        (∀ x ∈ H, d/2 < ((H.filter (R x)).card : ℝ)) ∧
        (∀ S T : Finset V, S ∪ T = H → Disjoint S T →
          min (d * ((min S.card T.card : ℕ) : ℝ) / 10) (d^2/80) ≤
            ((rectangleEdges R S T).card : ℝ)))
    (S T : Finset V) (hpart : S ∪ T = B) (hdis : Disjoint S T) :
    min (d * ((min S.card T.card : ℕ) : ℝ) / 4) (d^2/80) ≤
      ((rectangleEdges R S T).card : ℝ) := by
  classical
  have hSB : S ⊆ B := fun v hv => hpart ▸ Finset.mem_union_left T hv
  have hTB : T ⊆ B := fun v hv => hpart ▸ Finset.mem_union_right S hv
  have hsle : ((min S.card T.card : ℕ) : ℝ) ≤ S.card := by exact_mod_cast min_le_left S.card T.card
  have htle : ((min S.card T.card : ℕ) : ℝ) ≤ T.card := by exact_mod_cast min_le_right S.card T.card
  by_cases hs : (S.card : ℝ) ≤ d/2
  · apply (min_le_left _ _).trans
    have h := small_side_cut_bound R B S T hpart.ge hs (fun u hu => hk.trans (hdeg u (hSB hu)))
    linarith only [h,mul_le_mul_of_nonneg_left hsle hd.le]
  by_cases ht : (T.card : ℝ) ≤ d/2
  · apply (min_le_left _ _).trans
    have hB : B ⊆ T ∪ S := by rw [Finset.union_comm T S,hpart]
    have h := small_side_cut_bound R B T S hB ht (fun u hu => hk.trans (hdeg u (hTB hu)))
    rw [← cutTranspose R hsym S T] at h
    linarith only [h,mul_le_mul_of_nonneg_left htle hd.le]
  apply (min_le_right _ _).trans
  by_contra! hmass
  let Xs := S.filter (fun u => d/10 ≤ ((T.filter (R u)).card : ℝ))
  let Xt := T.filter (fun v => d/10 ≤ ((S.filter (R v)).card : ℝ))
  let X := Xs ∪ Xt
  have hx : (X.card : ℝ) < d/4 := exposed_vertices_lt_quarter R hsym S T hd hmass
  have surviving (W : Finset V) (hW : ¬ (W.card : ℝ) ≤ d/2) : (W \ X).Nonempty := by
    by_contra hnone
    have hWX : W ⊆ X := by
      intro w hw
      by_contra hwX
      exact hnone ⟨w,Finset.mem_sdiff.mpr ⟨hw,hwX⟩⟩
    have hh : (W.card : ℝ) ≤ X.card := by exact_mod_cast Finset.card_le_card hWX
    linarith only [hh,hx,hd,lt_of_not_ge hW]
  have hedge : ∃ u ∈ S \ X, ∃ v ∈ T \ X, R u v := by
    by_contra hnone
    have h := hsep S T X hpart hdis (surviving S hs) (surviving T ht)
      (fun u hu v hv he => hnone ⟨u,hu,v,hv,he⟩)
    linarith only [h,hx,hk,hd]
  obtain ⟨u,hu,v,hv,he⟩ := hedge
  obtain ⟨huS,huX⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨hvT,hvX⟩ := Finset.mem_sdiff.mp hv
  have loU : ((T.filter (R u)).card : ℝ) < d/10 :=
    lt_of_not_ge (fun h => huX (Finset.mem_union_left Xt (Finset.mem_filter.mpr ⟨huS,h⟩)))
  have loV : ((S.filter (R v)).card : ℝ) < d/10 :=
    lt_of_not_ge (fun h => hvX (Finset.mem_union_right Xs (Finset.mem_filter.mpr ⟨hvT,h⟩)))
  obtain ⟨H,Hsub,huH,hvH,hHdeg,hHcuts⟩ := hcopy u (hSB huS) v (hTB hvT) he
  have hsub : H ⊆ S ∪ T := hpart.symm ▸ Hsub
  have hparts : (H ∩ S) ∪ (H ∩ T) = H := by
    apply Finset.ext
    intro z
    simp only [Finset.mem_union,Finset.mem_inter]
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (Finset.mem_union.mp (hsub h)).imp (fun hs0 => ⟨h,hs0⟩) (fun ht0 => ⟨h,ht0⟩)⟩
  have hdj : Disjoint (H ∩ S) (H ∩ T) := Finset.disjoint_left.mpr (fun _ hu0 hv0 =>
    Finset.disjoint_left.mp hdis (Finset.mem_inter.mp hu0).2 (Finset.mem_inter.mp hv0).2)
  exact (not_le_of_gt hmass) (cut_bound_of_crossing_seed R H S T hsub u v huH hvH hd.le
    hHdeg loU loV (hHcuts _ _ hparts hdj))

end
end DenseVTSpanning
