module

public import SL_Hall
public import Mathlib.Tactic

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

private theorem weighted_hall {D E : Type*} [Fintype D] [Fintype E]
    (w : D → E → ℝ) (h0 : ∀ i e, 0 ≤ w i e) (hrow : ∀ i, ∑ e, w i e = 1)
    (hcol : ∀ e, ∑ i, w i e ≤ 1) :
    ∃ f : D → E, Function.Injective f ∧ ∀ i, 0 < w i (f i) := by
  classical
  let near (i : D) := Finset.univ.filter (fun e => 0 < w i e)
  have hall (S : Finset D) : S.card ≤ (S.biUnion near).card := by
    let N := S.biUnion near
    have hs (i : D) (hi : i ∈ S) : ∑ e ∈ N, w i e = 1 := by
      rw [← hrow i]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      apply le_antisymm _ (h0 i e)
      by_contra! hp
      exact he (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩)
    have hc (e : E) : ∑ i ∈ S, w i e ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h0 i e)).trans (hcol e)
    have hreal : (S.card : ℝ) ≤ (N.card : ℝ) := calc
      _ = ∑ i ∈ S, ∑ e ∈ N, w i e := by
        rw [Finset.sum_congr rfl hs]
        simp
      _ = ∑ e ∈ N, ∑ i ∈ S, w i e := Finset.sum_comm
      _ ≤ ∑ _e ∈ N, (1:ℝ) := Finset.sum_le_sum (fun e _ => hc e)
      _ = _ := by simp
    exact_mod_cast hreal
  obtain ⟨f,hinj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  exact ⟨f,hinj,fun i => (Finset.mem_filter.mp (hf i)).2⟩

/-- Rounding fractional assignment to whole objects with prescribed integer
quotas, using only positive incidences of the input assignment. -/
theorem fractional_quota_assignment {T E : Type*} [Fintype T] [Fintype E]
    (quota : T → ℕ) (w : T → E → ℝ)
    (h0 : ∀ t e, 0 ≤ w t e) (hrow : ∀ t, ∑ e, w t e = quota t)
    (hcol : ∀ e, ∑ t, w t e = 1) :
    ∃ owner : E → T, (∀ e, 0 < w (owner e) e) ∧
      ∀ t, (Finset.univ.filter (fun e => owner e = t)).card = quota t := by
  classical
  let D := Σ t, Fin (quota t)
  let v (z : D) (e : E) := w z.1 e / quota z.1
  have vnon (z : D) (e : E) : 0 ≤ v z e := div_nonneg (h0 _ _) (Nat.cast_nonneg _)
  have vrow (z : D) : ∑ e, v z e = 1 := by
    have hp : (0:ℝ) < quota z.1 := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) z.2.isLt)
    simp only [v,← Finset.sum_div,hrow,div_self hp.ne']
  have vcol (e : E) : ∑ z, v z e ≤ 1 := by
    rw [← hcol e]
    change ∑ z : Σ t, Fin (quota t), w z.1 e / quota z.1 ≤ _
    rw [Fintype.sum_sigma]
    apply Finset.sum_le_sum
    intro t _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    by_cases hz : quota t = 0
    · simpa [hz] using h0 t e
    · have hn : (quota t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
      exact le_of_eq (by field_simp [hn])
  obtain ⟨f,hf,hpos⟩ := weighted_hall v vnon vrow vcol
  have eqcard : Fintype.card D = Fintype.card E := by
    have h : (∑ t, (quota t : ℝ)) = (Fintype.card E : ℝ) := calc
      _ = ∑ t, ∑ e, w t e := Finset.sum_congr rfl (fun t _ => (hrow t).symm)
      _ = ∑ e, ∑ t, w t e := Finset.sum_comm
      _ = _ := by simp only [hcol,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    simpa only [D,Fintype.card_sigma,Fintype.card_fin] using
      (show (∑ t, quota t) = Fintype.card E by exact_mod_cast h)
  let e : D ≃ E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,eqcard⟩)
  let owner (y : E) : T := (e.symm y).1
  refine ⟨owner,?_,?_⟩
  · intro y
    have h := hpos (e.symm y)
    change 0 < w (owner y) (e (e.symm y)) / quota (owner y) at h
    rw [e.apply_symm_apply] at h
    by_contra! hz
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg _))) h
  · intro t
    let g (i : Fin (quota t)) := e ⟨t,i⟩
    have gi : Function.Injective g := by
      intro x y h
      exact Fin.ext (congrArg (fun z : D => z.2.val) (e.injective h))
    have he : Finset.univ.filter (fun y => owner y = t) = Finset.univ.image g := by
      ext y
      constructor
      · intro hy
        have ht := (Finset.mem_filter.mp hy).2
        change (e.symm y).1 = t at ht
        cases hbi : e.symm y with
        | mk b i =>
          rw [hbi] at ht
          change b = t at ht
          subst b
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(congrArg e hbi).symm.trans (e.apply_symm_apply y)⟩
      · intro hy
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [owner,g]⟩
    rw [he,Finset.card_image_of_injective _ gi]
    simp

end
end DenseVTSpanning
