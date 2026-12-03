module

public import SL_LongCycleFactor

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Remove a previously used vertex set and factor the actual remaining
vertices into physical directed cycles, each of order at least b*m/128
with m the original order. The deletion is chosen before the factor. -/
theorem physical_residual_long_factor {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (W : Finset V) (g b τ : ℝ)
    (hg : 0 < g) (hg1 : g ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (ht : 0 ≤ τ) (ht1 : τ ≤ 1/4)
    (hscale : 128 ≤ g*(b*(Fintype.card V:ℝ)))
    (hW : (W.card:ℝ) ≤ g*Fintype.card V/4)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hout : ∀ v, (2*τ+b/8+g/4)*(Fintype.card V:ℝ)+1 ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ v, (2*τ+b/8+g/4)*(Fintype.card V:ℝ)+1 ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ)) :
    let A := Finset.univ \ W
    ∃ p : Equiv.Perm (↥A), (∀ u : A, R u.val (p u).val) ∧
      ∀ C : Finset (↥A), C.Nonempty → p.IsCycleOn (C : Set (↥A)) →
        b*(Fintype.card V:ℝ)/128 ≤ C.card := by
  classical
  let A := Finset.univ \ W
  let m : ℝ := Fintype.card V
  let a : ℝ := A.card
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hsum : a + (W.card:ℝ) = m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    simpa only [a,A,m,Nat.cast_add,Finset.card_univ] using (congrArg (fun n : ℕ => (n:ℝ)) h)
  have ha : a ≤ m := by linarith only [hsum,Nat.cast_nonneg W.card (α := ℝ)]
  have hlarge : (1-g/4)*m ≤ a := by change (W.card:ℝ) ≤ g*m/4 at hW; linarith only [hsum,hW]
  have hhalf : m ≤ 2*a := by nlinarith only [hlarge, mul_nonneg (sub_nonneg.mpr hg1) hm0,hm0]
  have bm : 128 ≤ b*m := by
    change 128 ≤ g*(b*m) at hscale
    linarith only [hscale,mul_le_mul_of_nonneg_right hg1 (mul_nonneg hb.le hm0)]
  have gm : 128 ≤ g*m := by
    change 128 ≤ g*(b*m) at hscale
    nlinarith only [hscale,mul_le_mul_of_nonneg_right hb1 (mul_nonneg hg.le hm0)]
  have pos : 0 < a := by
    by_contra! hn
    have hm : m = 0 := by linarith
    rw [hm,mul_zero] at bm; norm_num at bm
  have hbare : TwoSidedRectangle R A A (g/2) (b/2) (2*τ) := by
    have h := rectangle_restrict_faults R (fun _ _ => False) (fun _ => none)
      Finset.univ Finset.univ A A (Finset.subset_univ _) (Finset.subset_univ _) rfl
      g b τ hg.le hg1 hb.le ht ht1 (by simpa only [Finset.card_univ] using hlarge)
      0 (by simp) (by
        simp only [Nat.cast_zero,zero_add,one_mul,Finset.card_univ]
        change m ≤ b*m^2/2
        nlinarith only [mul_le_mul_of_nonneg_right bm hm0,hm0]) hrect
    have e : survivingRectangleRelation R (fun _ _ => False) (fun _ => none) = R := by
      funext x y
      simp [survivingRectangleRelation]
    rw [e] at h
    exact h
  let e : A ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have he : Finset.univ.map e = A := by
    ext v
    simp only [Finset.mem_map,Finset.mem_univ,true_and,e]
    exact ⟨fun ⟨x,h⟩ => h ▸ x.property,fun h => ⟨⟨v,h⟩,rfl⟩⟩
  let r (x y : A) := R x.val y.val
  have hA : Fintype.card (↥A) = A.card := Fintype.card_coe _
  have hr : TwoSidedRectangle r Finset.univ Finset.univ (g/2) (b/2) (2*τ) := by
    apply rectangle_pullback R e e
    rwa [he]
  have hdeg (P : V → Prop) (hP : (2*τ+b/8+g/4)*m+1 ≤ ((Finset.univ.filter P).card:ℝ)) :
      (2*τ+b/16)*a+1 ≤ ((Finset.univ.filter (fun u : A => P u.val)).card:ℝ) := by
    let Y := Finset.univ.filter (fun u : A => P u.val)
    have hcov : Finset.univ.filter P ⊆ Y.map e ∪ W := by
      intro v hv
      by_cases hw : v ∈ W
      · exact Finset.mem_union_right _ hw
      · have hvA : v ∈ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hw⟩
        exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨⟨v,hvA⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩,rfl⟩)
    have keep := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [Finset.card_map] at keep
    have keep' : ((Finset.univ.filter P).card:ℝ) ≤ (Y.card:ℝ)+W.card := by exact_mod_cast keep
    change (W.card:ℝ) ≤ g*m/4 at hW
    change _ ≤ (Y.card:ℝ)
    nlinarith only [hP,keep',hW,mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*τ+b/16 by positivity),
      mul_nonneg hb.le hm0]
  have hab : 12 ≤ (g/2)*(b/2*a) := by
    change 128 ≤ g*(b*m) at hscale
    nlinarith only [hscale,mul_le_mul_of_nonneg_left hhalf (mul_nonneg hg.le hb.le)]
  obtain ⟨p,hp,hc⟩ := residual_factor_floor r (g/2) (b/2) (2*τ)
    (by rw [hA]; exact Nat.cast_pos.mp pos) (half_pos hg) (by linarith) (by positivity)
    (by positivity) (by rw [hA]; change 2 ≤ g/2*a; nlinarith only [gm,mul_le_mul_of_nonneg_left hhalf hg.le])
    (by simpa only [hA] using hab) hr (fun u => by
      rw [hA]; simpa only [show b/2/8=b/16 by ring] using hdeg (R u.val) (hout u.val))
    (fun u => by
      rw [hA]
      change (2*τ+b/2/16)*a ≤ _
      have h := hdeg (fun v => R v u.val) (hin u.val)
      change (2*τ+b/2/16)*a ≤ ((Finset.univ.filter (fun v : A => R v.val u.val)).card:ℝ)
      nlinarith only [h,mul_nonneg hb.le ha0])
  refine ⟨p,hp,?_⟩
  intro C hn hC
  have ho := hc C hn hC
  have hof : ((⌊b/2*a/16⌋₊:ℕ):ℝ) ≤ C.card := by rw [hA] at ho; exact_mod_cast ho
  have hf := Nat.lt_floor_add_one (b/2*a/16)
  nlinarith only [hf,hof,mul_le_mul_of_nonneg_left hhalf hb.le,bm]

end
end DenseVTSpanning
