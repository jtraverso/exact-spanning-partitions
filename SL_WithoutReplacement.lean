module

public import Mathlib

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private def sampledProduct (w : V → ℝ) (S : Finset V) (π : Equiv.Perm V) : ℝ :=
  ∏ j ∈ S, w (π j)

private def swapPositions (i a : V) : Equiv.Perm V ≃ Equiv.Perm V where
  toFun π := (Equiv.swap i a).trans π
  invFun π := (Equiv.swap i a).trans π
  left_inv π := by
    ext v
    change π (Equiv.swap i a (Equiv.swap i a v)) = π v
    rw [Equiv.swap_apply_self]
  right_inv π := by
    ext v
    change π (Equiv.swap i a (Equiv.swap i a v)) = π v
    rw [Equiv.swap_apply_self]

private theorem sampledProduct_swap_fixed (w : V → ℝ) (S : Finset V)
    (i a : V) (hi : i ∉ S) (ha : a ∉ S) (π : Equiv.Perm V) :
    sampledProduct w S (swapPositions i a π) = sampledProduct w S π := by
  apply Finset.prod_congr rfl
  intro j hj
  change w (π (Equiv.swap i a j)) = w (π j)
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  have hja : j ≠ a := fun h => ha (h ▸ hj)
  rw [Equiv.swap_apply_of_ne_of_ne hji hja]

/-- In the sample-product weighted sum, an unexamined coordinate contributes
at most any specified coordinate. The difference for an examined coordinate
is controlled by a weighted square after exchanging the two coordinates. -/
private theorem sample_exchange_le (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (S : Finset V) (a i : V) (ha : a ∉ S) :
    (∑ π : Equiv.Perm V, sampledProduct w S π * w (π a)) ≤
      ∑ π : Equiv.Perm V, sampledProduct w S π * w (π i) := by
  let f (j : V) (π : Equiv.Perm V) := sampledProduct w S π * w (π j)
  have hpair (π : Equiv.Perm V) :
      f a π + f a (swapPositions i a π) ≤ f i π + f i (swapPositions i a π) := by
    have hleft : swapPositions i a π i = π a := by
      change π (Equiv.swap i a i) = π a
      rw [Equiv.swap_apply_left]
    have hright : swapPositions i a π a = π i := by
      change π (Equiv.swap i a a) = π i
      rw [Equiv.swap_apply_right]
    dsimp only [f]
    by_cases hi : i ∈ S
    · have hfixed := sampledProduct_swap_fixed w (S.erase i) i a
          (by simp) (fun h => ha (Finset.mem_erase.mp h).2) π
      have hsplit (p : Equiv.Perm V) :
          sampledProduct w S p = w (p i) * sampledProduct w (S.erase i) p := by
        calc
          _ = sampledProduct w (insert i (S.erase i)) p :=
            congrArg (fun T => sampledProduct w T p) (Finset.insert_erase hi).symm
          _ = _ := by
            unfold sampledProduct
            rw [Finset.prod_insert (show i ∉ S.erase i by simp)]
      have hpos : 0 ≤ sampledProduct w (S.erase i) π := Finset.prod_nonneg (fun j _ => hw (π j))
      rw [hsplit π, hsplit (swapPositions i a π), hfixed, hleft, hright]
      nlinarith only [mul_nonneg hpos (sq_nonneg (w (π i) - w (π a)))]
    · rw [sampledProduct_swap_fixed w S i a hi ha π, hleft, hright]
      linarith
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun π _ => hpair π)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    (swapPositions i a).sum_comp (f a), (swapPositions i a).sum_comp (f i)] at hp
  change (∑ π, f a π) ≤ ∑ π, f i π
  linarith only [hp]

private theorem sample_insert_bound (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (S : Finset V) (a : V) (ha : a ∉ S) :
    (Fintype.card V : ℝ) * (∑ π : Equiv.Perm V, sampledProduct w (insert a S) π) ≤
      (∑ j : V, w j) * ∑ π : Equiv.Perm V, sampledProduct w S π := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ => sample_exchange_le w hw S a i ha)
  have hout :
      (∑ π : Equiv.Perm V, sampledProduct w S π * w (π a)) =
        ∑ π : Equiv.Perm V, sampledProduct w (insert a S) π := by
    apply Finset.sum_congr rfl
    intro π _
    simp [sampledProduct, ha, mul_comm]
  have hin :
      (∑ i : V, ∑ π : Equiv.Perm V, sampledProduct w S π * w (π i)) =
        (∑ v : V, w v) * ∑ π : Equiv.Perm V, sampledProduct w S π := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ π : Equiv.Perm V, sampledProduct w S π * (∑ v : V, w v) := by
        apply Finset.sum_congr rfl
        intro π _
        rw [← Finset.mul_sum, Equiv.sum_comp π w]
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  rw [hout, hin] at h
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- The mean product in a uniform sample without replacement is bounded by
the product of the means in independent draws, for arbitrary nonnegative weights. -/
theorem sample_product_le_mean_pow [Nonempty V] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (S : Finset V) :
    (∑ π : Equiv.Perm V, ∏ j ∈ S, w (π j)) / (Fintype.card (Equiv.Perm V) : ℝ) ≤
      ((∑ v : V, w v) / (Fintype.card V : ℝ)) ^ S.card := by
  classical
  let μ := (∑ v : V, w v) / (Fintype.card V : ℝ)
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hk : 0 < (Fintype.card (Equiv.Perm V) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm V))
  have hm : 0 ≤ μ := div_nonneg (Finset.sum_nonneg (fun v _ => hw v)) hn.le
  have hind (T : Finset V) : (∑ π : Equiv.Perm V, sampledProduct w T π) ≤
      μ ^ T.card * (Fintype.card (Equiv.Perm V) : ℝ) := by
    induction T using Finset.induction_on with
    | empty => simp [sampledProduct]
    | @insert a T ha ih =>
      have hstep := sample_insert_bound w hw T a ha
      calc
        _ ≤ ((∑ v : V, w v) * (∑ π : Equiv.Perm V, sampledProduct w T π)) /
            (Fintype.card V : ℝ) := (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using hstep)
        _ = μ * (∑ π : Equiv.Perm V, sampledProduct w T π) := by dsimp [μ]; ring
        _ ≤ μ * (μ ^ T.card * (Fintype.card (Equiv.Perm V) : ℝ)) :=
          mul_le_mul_of_nonneg_left ih hm
        _ = _ := by simp [ha, pow_succ] <;> ring
  exact (div_le_iff₀ hk).mpr (hind S)

end

end DenseVTSpanning
