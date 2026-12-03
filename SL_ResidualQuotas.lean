module

public import Mathlib

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- Round proportional allocations of the balanced leftover pairs. The
integer sum is exact and every coordinate is rounded down or up by less
than one, including coordinates with zero weight. -/
theorem round_residual_quotas {I : Type*} [Fintype I]
    (x : I → ℝ) (r : ℕ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = (r : ℝ)) :
    ∃ Q : I → ℕ, (∑ i, Q i) = r ∧ ∀ i, |(Q i : ℝ) - x i| < 1 := by
  classical
  let f (i : I) := ⌊x i⌋₊
  let W := Finset.univ.filter (fun i => (f i : ℝ) < x i)
  have hlo (i : I) : (f i : ℝ) ≤ x i := Nat.floor_le (hx i)
  have hhi (i : I) : x i < (f i : ℝ)+1 := Nat.lt_floor_add_one _
  have hf : (∑ i, f i) ≤ r := by
    have h := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlo i)).trans_eq hs
    exact_mod_cast h
  have hceil (i : I) : x i ≤ (f i : ℝ) + (if i ∈ W then (1:ℝ) else 0) := by
    by_cases hi : i ∈ W
    · simpa [hi] using (hhi i).le
    · have he : ¬(f i : ℝ) < x i := by simpa [W] using hi
      simpa [hi] using le_of_not_gt he
  have hbound : r ≤ (∑ i, f i) + W.card := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hceil i)
    rw [hs,Finset.sum_add_distrib,← Finset.sum_filter] at h
    have hW : Finset.univ.filter (fun i => i ∈ W) = W := by ext; simp
    simp only [hW,Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  obtain ⟨D,hD,hd⟩ := Finset.exists_subset_card_eq (show r - ∑ i, f i ≤ W.card by omega)
  let Q (i : I) := f i + if i ∈ D then 1 else 0
  refine ⟨Q,?_,?_⟩
  · have e : Finset.univ.filter (fun i => i ∈ D) = D := by ext; simp
    simp only [Q,Finset.sum_add_distrib,← Finset.sum_filter,e,Finset.sum_const,smul_eq_mul,mul_one]
    omega
  · intro i
    by_cases hi : i ∈ D
    · have hw := (Finset.mem_filter.mp (hD hi)).2
      change (f i : ℝ) < x i at hw
      simp only [Q,hi,if_true,Nat.cast_add,Nat.cast_one,abs_lt]
      constructor <;> linarith only [hw,hhi i]
    · simp only [Q,hi,if_false,add_zero,abs_lt]
      constructor <;> linarith only [hlo i,hhi i]

/-- After allocating positive and negative singleton demands, the same
number of intact pairs supplies the deficit on either side. Leftovers
have equal size and are available for balanced redistribution. -/
theorem paired_residual_quotas (fA fB hp hm : ℕ) (h : hp+fA = hm+fB) :
    let q := hp-fB
    q = hm-fA ∧ hp ≤ fB+q ∧ hm ≤ fA+q ∧
    fB+q-hp = fA+q-hm ∧ fB+q-hp ≤ min fA fB := by
  dsimp only
  omega

end
end DenseVTSpanning
