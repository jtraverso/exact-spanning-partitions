module

public import SL_PrefactorCycles
public import SL_PrefactorGrowth
public import SL_PrescribedFactor

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A physical spanning cycle factor with no nonempty cycle shorter than k.
The only inputs are the two-sided rectangle bound, semidegrees, and the
displayed numerical budgets on k and the ambient order. -/
theorem rectangle_long_cycle_factor (R : V → V → Prop) [DecidableRel R]
    (g b τ : ℝ) (k : ℕ) (hm : 0 < Fintype.card V) (hg : 0 < g) (hg1 : g ≤ 1)
    (ht : 0 ≤ τ) (hgM : 2 ≤ g * Fintype.card V) (hbg : 12 ≤ g * (b * Fintype.card V))
    (hk : 4*(k:ℝ) ≤ b*Fintype.card V)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hout : ∀ v, τ*(Fintype.card V : ℝ) + 2*(k:ℝ) + 1 ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ x, τ*(Fintype.card V : ℝ) + k ≤ ((Finset.univ.filter (fun v => R v x)).card:ℝ)) :
    ∃ p : Equiv.Perm V, (∀ u, R u (p u)) ∧
      ∀ C : Finset V, C.Nonempty → p.IsCycleOn (C : Set V) → k ≤ C.card := by
  classical
  let good (s : ℕ) (p : Equiv.Perm V) := (∀ u, R u (p u)) ∧
    ∀ C : Finset V, C.Nonempty → p.IsCycleOn (C : Set V) → s ≤ C.card
  have hm' : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr hm
  have hbm : 0 < b*(Fintype.card V : ℝ) := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hg.le hn
    linarith
  have mass : 0 < b*(Fintype.card V : ℝ)^2 := by
    rw [pow_two, ← mul_assoc]; exact mul_pos hbm hm'
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have build (s : ℕ) (hs : s ≤ k) : ∃ p, good s p := by
    induction s with
    | zero =>
      obtain ⟨p,hp⟩ := rectangle_spanning_cycle_factor R g b τ hg.le hrect mass
        (fun v => by linarith only [hout v,hk0]) (fun v => by linarith only [hin v,hk0])
      exact ⟨p,hp,fun _ _ _ => Nat.zero_le _⟩
    | succ s ih =>
      obtain ⟨p₀,h₀⟩ := ih (by omega)
      let has (c : ℕ) := ∃ p, good s p ∧ (factorCyclesOfOrder p s).card = c
      have hex : ∃ c, has c := ⟨_,p₀,h₀,rfl⟩
      obtain ⟨p,hp,hmin⟩ := Nat.find_spec hex
      refine ⟨p,hp.1,?_⟩
      intro C hC hcy
      by_contra! hshort
      have horder : C.card = s := Nat.le_antisymm (by omega) (hp.2 C hC hcy)
      obtain ⟨x,hx⟩ := hC
      have hvalid : PrefactorValid R x p := by
        intro y _
        simpa only [p.apply_symm_apply] using hp.1 (p.symm y)
      obtain ⟨j,_,p',hpath,hend,hphysical⟩ := prefactor_reachable_closure_at_scale
        R (fun t => prefactorEnds x t k) x p C (2*k) g b τ hm hg hg1 ht hgM hbg
        (by push_cast; linarith only [hk]) hvalid (fun t => prefactorEnds_card x t k) hrect
        (by push_cast; exact hout _) (by
          have hc : (C.card:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
          linarith only [hin x,hc])
      obtain ⟨less,inherits⟩ := guardedSteps_improve_cycles hpath hx hcy (by omega) hend
      have hgood : good s p' := by
        refine ⟨hphysical,?_⟩
        intro D hd hD
        by_contra! bad
        exact (not_lt_of_ge (hp.2 D hd (inherits D (by omega) hD).2)) bad
      have lower := Nat.find_min' hex (show has (factorCyclesOfOrder p' s).card from ⟨p',hgood,rfl⟩)
      rw [horder,hmin] at less
      exact (not_lt_of_ge lower) less
  exact build k le_rfl

/-- The residual factor has minimum cycle length floor(bm/16), uniformly in
the strict semidegree reserve and without an assumption on an initial factor. -/
theorem residual_factor_floor (R : V → V → Prop) [DecidableRel R]
    (g b τ : ℝ) (hm : 0 < Fintype.card V) (hg : 0 < g) (hg1 : g ≤ 1)
    (ht : 0 ≤ τ) (hb : 0 ≤ b) (hgM : 2 ≤ g*Fintype.card V)
    (hbg : 12 ≤ g*(b*Fintype.card V))
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hout : ∀ v, (τ+b/8)*(Fintype.card V:ℝ)+1 ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ x, (τ+b/16)*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun v => R v x)).card:ℝ)) :
    ∃ p : Equiv.Perm V, (∀ u, R u (p u)) ∧ ∀ C : Finset V, C.Nonempty →
      p.IsCycleOn (C : Set V) → ⌊b*(Fintype.card V:ℝ)/16⌋₊ ≤ C.card := by
  have hn : 0 ≤ b*(Fintype.card V:ℝ) := mul_nonneg hb (Nat.cast_nonneg _)
  have hf := Nat.floor_le (show 0 ≤ b*(Fintype.card V:ℝ)/16 by positivity)
  apply rectangle_long_cycle_factor R g b τ _ hm hg hg1 ht hgM hbg
    (by linarith only [hf,hn]) hrect
  · intro v
    linarith only [hf,hout v]
  · intro v
    linarith only [hf,hin v]

end
end DenseVTSpanning
