module

public import SL_RectangleMatching

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

private def univSideEquiv (U : Type*) [Fintype U] : U ≃ ↥(Finset.univ : Finset U) :=
  ⟨fun u => ⟨u,Finset.mem_univ u⟩,Subtype.val,fun _ => rfl,fun _ => Subtype.ext rfl⟩

/-- One perfect matching simultaneously separates all left and right terminals.
The images of the right terminals under its inverse and the left terminals
therefore define an injection of the joint terminal set. -/
theorem opposite_pair_terminal_matching {U V I : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype I] (R : U → V → Prop)
    (s : I ↪ U) (t : I ↪ V) (r : I)
    (g β τ γ : ℝ) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ) (hδ : 2*τ ≤ γ)
    (rect : TwoSidedRectangle R Finset.univ Finset.univ g β τ)
    (rows : ∀ u, γ*(Fintype.card U:ℝ) ≤ ((Finset.univ.filter (R u)).card:ℝ))
    (cols : ∀ v, γ*(Fintype.card U:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (count : (Fintype.card I:ℝ) ≤ min (g^2) β * Fintype.card U/128) :
    ∃ (μ : U ≃ V) (ends : I × Bool ↪ U),
      (∀ u, R u (μ u)) ∧ (∀ i j, μ (s i) ≠ t j) ∧
      ∀ i, ends (i,false) = s i ∧ μ (ends (i,true)) = t i := by
  classical
  let S := Finset.univ.map s
  let T := Finset.univ.map t
  let m := (Fintype.card U:ℝ)
  let q := (Fintype.card I:ℝ)
  letI : Nonempty U := ⟨s r⟩
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have qle : q ≤ m := Nat.cast_le.mpr (Fintype.card_le_of_injective s s.injective)
  have small : q ≤ β*m/128 := count.trans (by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le) (by norm_num))
  have room : τ*m+q ≤ γ*m := by
    have h1 := mul_le_mul_of_nonneg_right (hbg.trans hgt) hm.le
    have h2 := mul_le_mul_of_nonneg_right hδ hm.le
    nlinarith only [small,h1,h2,hq]
  have cost : q*q < β*m^2 := by
    have hs : q < β*m := by linarith only [small,mul_pos hb hm]
    nlinarith only [mul_le_mul_of_nonneg_left qle hq,mul_lt_mul_of_pos_right hs hm]
  obtain ⟨e, he⟩ := rectangle_perfectMatching_avoid R Finset.univ Finset.univ S T g β τ
    (hb.le.trans hbg) rect (fun u _ => by simpa [T,m,q] using room.trans (rows u))
    (fun v _ => by simpa [S,m,q] using room.trans (cols v)) (by simpa [S,T,m,q] using cost)
  let μ := ((univSideEquiv U).trans e).trans (univSideEquiv V).symm
  have physical (u : U) : R u (μ u) := (he ((univSideEquiv U) u)).1
  have sep (i j : I) : μ (s i) ≠ t j := by
    intro h
    apply (he ((univSideEquiv U) (s i))).2
    refine ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    change μ (s i) ∈ T
    rw [h]
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have dis (i j : I) : s i ≠ μ.symm (t j) := fun h => sep i j (by simpa using congrArg μ h)
  let f : I × Bool → U := fun z => if z.2 then μ.symm (t z.1) else s z.1
  have inj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c
    · exact Prod.ext (s.injective h) rfl
    · exact (dis i j h).elim
    · exact (dis j i h.symm).elim
    · exact Prod.ext (t.injective (μ.symm.injective h)) rfl
  exact ⟨μ,⟨f,inj⟩,physical,sep,fun i => ⟨rfl,μ.apply_symm_apply _⟩⟩

end
end DenseVTSpanning
