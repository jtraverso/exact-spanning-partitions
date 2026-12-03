module

public import SL_BinaryMargins

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Integer transport with the exact prescribed row and column sums. Each
entry is its original floor or ceiling and changes by strictly less than one. -/
theorem round_transport_margins {I J : Type*} [Fintype I] [Fintype J]
    (X : I → J → ℝ) (R : I → ℕ) (C : J → ℕ) (hX : ∀ i j, 0 ≤ X i j)
    (hr : ∀ i, ∑ j, X i j = R i) (hc : ∀ j, ∑ i, X i j = C j) :
    ∃ N : I → J → ℕ, (∀ i, ∑ j, N i j = R i) ∧ (∀ j, ∑ i, N i j = C j) ∧
      ∀ i j, (N i j = ⌊X i j⌋₊ ∨ N i j = ⌈X i j⌉₊) ∧ |(N i j : ℝ)-X i j| < 1 := by
  let L (i : I) (j : J) := ⌊X i j⌋₊
  let F (i : I) (j : J) := X i j - (L i j : ℝ)
  let r (i : I) := R i - ∑ j, L i j
  let c (j : J) := C j - ∑ i, L i j
  have hL (i : I) (j : J) : (L i j : ℝ) ≤ X i j := Nat.floor_le (hX i j)
  have hU (i : I) (j : J) : X i j < (L i j : ℝ)+1 := Nat.lt_floor_add_one _
  have f0 (i : I) (j : J) : 0 ≤ F i j := sub_nonneg.mpr (hL i j)
  have f1 (i : I) (j : J) : F i j < 1 := by dsimp only [F]; linarith only [hU i j]
  have lr (i : I) : ∑ j, L i j ≤ R i := by
    exact_mod_cast (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hL i j)).trans_eq (hr i)
  have lc (j : J) : ∑ i, L i j ≤ C j := by
    exact_mod_cast (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hL i j)).trans_eq (hc j)
  have fr (i : I) : ∑ j, F i j = r i := by
    simp only [F,r,Finset.sum_sub_distrib,hr,Nat.cast_sub (lr i),Nat.cast_sum]
  have fc (j : J) : ∑ i, F i j = c j := by
    simp only [F,c,Finset.sum_sub_distrib,hc,Nat.cast_sub (lc j),Nat.cast_sum]
  obtain ⟨B,hBr,hBc,hB⟩ := binary_matrix_margins F r c f0 (fun i j => (f1 i j).le) fr fc
  refine ⟨fun i j => L i j+B i j,?_,?_,?_⟩
  · intro i
    rw [Finset.sum_add_distrib,hBr]
    exact Nat.add_sub_of_le (lr i)
  · intro j
    rw [Finset.sum_add_distrib,hBc]
    exact Nat.add_sub_of_le (lc j)
  · intro i j
    change (L i j + B i j = ⌊X i j⌋₊ ∨ L i j + B i j = ⌈X i j⌉₊) ∧
      |((L i j + B i j : ℕ) : ℝ) - X i j| < 1
    rcases hB i j with h|h
    · rw [h.1,Nat.add_zero]
      exact ⟨Or.inl rfl,abs_lt.mpr ⟨by linarith only [hU i j],by linarith only [hL i j]⟩⟩
    · have hlo : (L i j : ℝ) < X i j := sub_pos.mp h.2
      have hceil : L i j+1 = ⌈X i j⌉₊ := by
        have hx : (L i j : ℝ) < (⌈X i j⌉₊ : ℝ) := hlo.trans_le (Nat.le_ceil _)
        have hh : L i j < ⌈X i j⌉₊ := by exact_mod_cast hx
        exact le_antisymm hh (Nat.ceil_le_floor_add_one _)
      rw [h.1]
      refine ⟨Or.inr hceil,?_⟩
      push_cast
      exact abs_lt.mpr ⟨by linarith only [hU i j],by linarith only [hlo]⟩

/-- The proportional table on the positive remaining total. Its entries
differ from the ideal row-by-column allocations by strictly less than one,
and both sets of natural margins are met exactly. -/
theorem proportional_transport_margins {I J : Type*} [Fintype I] [Fintype J]
    (R : I → ℕ) (C : J → ℕ) (m : ℕ) (hm : 0 < m)
    (hr : ∑ i, R i = m) (hc : ∑ j, C j = m) :
    let X := fun i j => (R i : ℝ)*(C j : ℝ)/m
    ∃ N : I → J → ℕ, (∀ i, ∑ j, N i j = R i) ∧ (∀ j, ∑ i, N i j = C j) ∧
      ∀ i j, (N i j = ⌊X i j⌋₊ ∨ N i j = ⌈X i j⌉₊) ∧ |(N i j : ℝ)-X i j| < 1 := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hr' : ∑ i, (R i : ℝ) = m := by exact_mod_cast hr
  have hc' : ∑ j, (C j : ℝ) = m := by exact_mod_cast hc
  apply round_transport_margins (fun i j => (R i : ℝ)*(C j : ℝ)/m) R C
    (fun i j => by positivity)
  · intro i
    rw [← Finset.sum_div,← Finset.mul_sum,hc']
    exact mul_div_cancel_right₀ _ hm'
  · intro j
    rw [← Finset.sum_div,← Finset.sum_mul,hr']
    rw [mul_comm]
    exact mul_div_cancel_right₀ _ hm'

end
end DenseVTSpanning
