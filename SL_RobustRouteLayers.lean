module

public import SL_RobustGrowth

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Layer zero consists of the first neighbours. Subsequent layers retain every
vertex with at least q predecessors using the orientation of that step. -/
def robustRouteLayer (R : ℕ → V → V → Prop) (D : Finset V) (s : V) (q : ℝ) :
    ℕ → Finset V
  | 0 => D.filter (R 0 s)
  | j+1 => D.filter (fun v => q ≤
      (((robustRouteLayer R D s q j).filter (fun u => R (j+1) u v)).card : ℝ))

private theorem layer_subset (R : ℕ → V → V → Prop) (D : Finset V) (s : V) (q : ℝ)
    (j : ℕ) : robustRouteLayer R D s q j ⊆ D := by
  cases j <;> exact Finset.filter_subset _ _

private theorem restrict_count (A X : Finset V) (P : V → Prop) (hX : X ⊆ A) :
    (A.filter P).card ≤ (X.filter P).card + (A \ X).card := by
  apply (Finset.card_le_card ?_).trans (Finset.card_union_le (X.filter P) (A \ X))
  intro v hv
  obtain ⟨ha,hp⟩ := Finset.mem_filter.mp hv
  by_cases hx : v ∈ X
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hx⟩)

/-- Middle robust layers grow until they reach every allowed vertex. Up to
g*m/2 forbidden vertices may be excluded throughout, even as the orientation
changes on each step. -/
theorem robust_route_layers_saturate (R : ℕ → V → V → Prop) (A W : Finset V) (s : V)
    (g b τ : ℝ) (h : ℕ) (hm : 0 < A.card) (hb : 0 < b) (hg : 0 < g) (hgt : g ≤ τ)
    (hbt : b/2 ≤ τ) (hW : (W.card : ℝ) ≤ g*A.card/2)
    (hr : ∀ j, TwoSidedRectangle (R j) A A g b τ)
    (hout : 2*τ*A.card ≤ ((A.filter (R 0 s)).card : ℝ))
    (hin : ∀ j, ∀ v ∈ A, 2*τ*A.card ≤ ((A.filter (fun u => R j u v)).card : ℝ))
    (hlen : 2 < (h:ℝ)*g) :
    robustRouteLayer R (A \ W) s (b*A.card/2) h = A \ W := by
  let D := A \ W
  let q := b*(A.card:ℝ)/2
  let L := robustRouteLayer R D s q
  have hmR : (0 : ℝ) < A.card := Nat.cast_pos.mpr hm
  have hWt : (W.card : ℝ) ≤ τ*A.card := by
    linarith only [hW,mul_le_mul_of_nonneg_right hgt hmR.le,mul_pos hg hmR]
  have hqt : q ≤ τ*A.card := by
    dsimp [q]
    linarith only [mul_le_mul_of_nonneg_right hbt hmR.le]
  have hD : D ⊆ A := Finset.sdiff_subset
  have hAD : A \ D ⊆ W := by
    intro u hu
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hu
    by_contra hw
    exact hn (Finset.mem_sdiff.mpr ⟨ha,hw⟩)
  have lsub (j : ℕ) : L j ⊆ D := layer_subset R D s q j
  have full (j : ℕ) (hmiss : ((A \ L j).card : ℝ) ≤ τ*A.card) : L (j+1) = D := by
    apply Finset.Subset.antisymm (lsub _)
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨hv,?_⟩
    have hdeg := hin (j+1) v (hD hv)
    have hc := restrict_count A (L j) (fun u => R (j+1) u v) ((lsub j).trans hD)
    have hc' : ((A.filter (fun u => R (j+1) u v)).card : ℝ) ≤
        ((L j).filter (fun u => R (j+1) u v)).card + ((A \ L j).card : ℝ) := by exact_mod_cast hc
    linarith only [hdeg,hc',hmiss,hqt]
  have grow (j : ℕ) : L j = D ∨ τ*A.card+(j:ℝ)*(g*A.card/2) ≤ ((L j).card : ℝ) := by
    induction j with
    | zero =>
      right
      have hf := restrict_count A D (R 0 s) hD
      have hf' : ((A.filter (R 0 s)).card : ℝ) ≤ (L 0).card + ((A \ D).card : ℝ) := by
        change ((A.filter (R 0 s)).card : ℝ) ≤ (D.filter (R 0 s)).card + ((A \ D).card : ℝ)
        exact_mod_cast hf
      have hcount : ((A \ D).card : ℝ) ≤ W.card := Nat.cast_le.mpr (Finset.card_le_card hAD)
      push_cast
      linarith only [hout,hf',hcount,hWt]
    | succ j ih =>
      rcases ih with he|hh
      · left
        apply full
        rw [he]
        exact (Nat.cast_le.mpr (Finset.card_le_card hAD)).trans hWt
      · by_cases hl : (1-τ)*A.card ≤ ((L j).card : ℝ)
        · left
          apply full
          have hc : ((A \ L j).card : ℝ)+(L j).card = A.card := by
            exact_mod_cast Finset.card_sdiff_add_card_eq_card ((lsub j).trans hD)
          linarith only [hl,hc]
        · right
          have hmid : τ*(A.card : ℝ) ≤ (L j).card := by
            linarith only [hh,mul_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j)
              (show 0 ≤ g*(A.card:ℝ)/2 by positivity)]
          let M := A.filter (fun v => q ≤ (((L j).filter (fun u => R (j+1) u v)).card : ℝ))
          have hG : ((L j).card : ℝ)+g*A.card < M.card :=
            robust_columns_grow_of_rectangle (R (j+1)) A A g b τ hb hm (hr _) (L j)
              ((lsub j).trans hD) ⟨hmid,(lt_of_not_ge hl).le⟩
          have hsub : M ⊆ L (j+1) ∪ W := by
            intro v hv
            obtain ⟨ha,hqv⟩ := Finset.mem_filter.mp hv
            by_cases hw : v ∈ W
            · exact Finset.mem_union_right _ hw
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,hw⟩,hqv⟩)
          have hc : (M.card : ℝ) ≤ (L (j+1)).card + (W.card:ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          push_cast
          nlinarith only [hh,hG,hc,hW]
  rcases grow h with he|hh
  · exact he
  · have hbound : ((L h).card : ℝ) ≤ A.card := Nat.cast_le.mpr (Finset.card_le_card ((lsub h).trans hD))
    have hlarge := mul_lt_mul_of_pos_right hlen hmR
    have hnon := mul_nonneg (hg.le.trans hgt) hmR.le
    exfalso
    nlinarith only [hlarge,hbound,hh,hnon]

end
end DenseVTSpanning
