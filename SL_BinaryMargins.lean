module

public import SL_FractionalQuotas

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Round a [0,1]-matrix with integral margins to a zero-one matrix having
the same margins, preserving every zero entry and every unit entry. -/
theorem binary_matrix_margins {I J : Type*} [Fintype I] [Fintype J]
    (F : I → J → ℝ) (r : I → ℕ) (c : J → ℕ)
    (h0 : ∀ i j, 0 ≤ F i j) (h1 : ∀ i j, F i j ≤ 1)
    (hr : ∀ i, ∑ j, F i j = r i) (hc : ∀ j, ∑ i, F i j = c j) :
    ∃ B : I → J → ℕ, (∀ i, ∑ j, B i j = r i) ∧ (∀ j, ∑ i, B i j = c j) ∧
      ∀ i j, (B i j = 0 ∧ F i j < 1) ∨ (B i j = 1 ∧ 0 < F i j) := by
  classical
  let quota : I ⊕ J → ℕ := Sum.elim r (fun j => Fintype.card I - c j)
  let w (t : I ⊕ J) (z : I × J) := t.elim
    (fun i => if z.1 = i then F z.1 z.2 else 0)
    (fun j => if z.2 = j then 1-F z.1 z.2 else 0)
  have cle (j : J) : c j ≤ Fintype.card I := by
    have h : (c j : ℝ) ≤ (Fintype.card I : ℝ) := by
      rw [← hc]
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i j))
    exact_mod_cast h
  have wnon (t : I ⊕ J) (z : I × J) : 0 ≤ w t z := by
    cases t with
    | inl i => dsimp only [w,Sum.elim_inl]; split <;> first | exact h0 _ _ | exact le_rfl
    | inr j => dsimp only [w,Sum.elim_inr]; split <;> first | exact sub_nonneg.mpr (h1 _ _) | exact le_rfl
  have wrow (t : I ⊕ J) : ∑ z, w t z = quota t := by
    cases t with
    | inl i =>
      simp [w,quota,Fintype.sum_prod_type,Finset.sum_ite_irrel,hr]
    | inr j =>
      simp [w,quota,Fintype.sum_prod_type,Finset.sum_sub_distrib,hc,Nat.cast_sub (cle j)]
  have wcol (z : I × J) : ∑ t, w t z = 1 := by
    simp [Fintype.sum_sum_type,w]
  obtain ⟨owner,hpos,hcount⟩ := fractional_quota_assignment quota w wnon wrow wcol
  have allowed (i : I) (j : J) : (owner (i,j) = Sum.inl i ∧ 0 < F i j) ∨
      (owner (i,j) = Sum.inr j ∧ F i j < 1) := by
    have h := hpos (i,j)
    cases he : owner (i,j) with
    | inl x =>
      rw [he] at h
      by_cases hi : i = x
      · subst x
        exact Or.inl ⟨rfl,by simpa [w] using h⟩
      · simp [w,hi] at h
    | inr y =>
      rw [he] at h
      by_cases hj : j = y
      · subst y
        exact Or.inr ⟨rfl,by simpa [w] using h⟩
      · simp [w,hj] at h
  let B (i : I) (j : J) : ℕ := if owner (i,j) = Sum.inl i then 1 else 0
  have row (i : I) :
      (Finset.univ.filter (fun j => owner (i,j) = Sum.inl i)).card = r i := by
    refine Eq.trans (?_ : _ = (Finset.univ.filter (fun z => owner z = Sum.inl i)).card)
      (by
        have ht := hcount (Sum.inl i)
        simp only [quota,Sum.elim_inl] at ht
        refine Eq.trans ?_ ht
        apply congrArg Finset.card
        ext z
        simp only [Finset.mem_filter,Finset.mem_univ,true_and])
    refine Finset.card_bij (fun j _ => (i,j)) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    · intro j _ k _ h
      exact congrArg Prod.snd h
    · rintro ⟨x,j⟩ hj
      have h := (Finset.mem_filter.mp hj).2
      rcases allowed x j with hx | hx
      · have he : x = i := Sum.inl.inj (hx.1.symm.trans h)
        subst x
        exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
      · simp [hx.1] at h
  have col (j : J) :
      (Finset.univ.filter (fun i => owner (i,j) = Sum.inr j)).card = Fintype.card I-c j := by
    refine Eq.trans (?_ : _ = (Finset.univ.filter (fun z => owner z = Sum.inr j)).card)
      (by
        have ht := hcount (Sum.inr j)
        simp only [quota,Sum.elim_inr] at ht
        refine Eq.trans ?_ ht
        apply congrArg Finset.card
        ext z
        simp only [Finset.mem_filter,Finset.mem_univ,true_and])
    refine Finset.card_bij (fun i _ => (i,j)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro i _ k _ h
      exact congrArg Prod.fst h
    · rintro ⟨i,y⟩ hi
      have h := (Finset.mem_filter.mp hi).2
      rcases allowed i y with hy | hy
      · simp [hy.1] at h
      · have he : y = j := Sum.inr.inj (hy.1.symm.trans h)
        subst y
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  refine ⟨B,?_,?_,?_⟩
  · intro i
    simpa only [B,Finset.card_filter] using row i
  · intro j
    have hadd : (∑ i, B i j) + (Finset.univ.filter (fun i => owner (i,j) = Sum.inr j)).card =
        Fintype.card I := by
      simp only [Finset.card_filter,← Finset.sum_add_distrib]
      calc
        _ = ∑ _i : I, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          rcases allowed i j with h|h <;> simp [B,h.1]
        _ = _ := by simp
    rw [col] at hadd
    have hle := cle j
    omega
  · intro i j
    rcases allowed i j with h|h
    · exact Or.inr ⟨by simp [B,h.1],h.2⟩
    · exact Or.inl ⟨by simp [B,h.1],h.2⟩

end
end DenseVTSpanning
