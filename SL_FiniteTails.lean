module

public import SL_WithoutReplacement

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def populationMean (w : V → ℝ) := (∑ v, w v) / Fintype.card V

private theorem mean_mono {u w : V → ℝ} (h : ∀ v, u v ≤ w v) :
    populationMean u ≤ populationMean w :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ => h v)) (Nat.cast_nonneg _)

private theorem mean_affine (a b : ℝ) (w : V → ℝ) :
    populationMean (fun v => a + b*w v) = a + b*populationMean w := by
  have hm : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold populationMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hm] <;> ring

private theorem exp_sample_mgf (f : V → ℝ) (S : Finset V) (u : ℝ)
    (hu : populationMean (fun v => Real.exp (f v)) ≤ Real.exp u) :
    (∑ p : Equiv.Perm V, Real.exp (∑ j ∈ S, f (p j))) / Fintype.card (Equiv.Perm V) ≤
      Real.exp ((S.card : ℝ)*u) := by
  calc
    _ = (∑ p : Equiv.Perm V, ∏ j ∈ S, Real.exp (f (p j))) /
        Fintype.card (Equiv.Perm V) := by simp only [Real.exp_sum]
    _ ≤ (populationMean (fun v => Real.exp (f v))) ^ S.card :=
      sample_product_le_mean_pow _ (fun _ => (Real.exp_pos _).le) S
    _ ≤ (Real.exp u)^S.card := pow_le_pow_left₀
      (div_nonneg (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (Nat.cast_nonneg _)) hu _
    _ = _ := by rw [Real.exp_nat_mul]

private theorem finite_exp_tail {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (B : Finset Ω) (f : Ω → ℝ) (u t : ℝ) (hB : ∀ p ∈ B, t ≤ f p)
    (hmgf : (∑ p, Real.exp (f p)) / Fintype.card Ω ≤ Real.exp u) :
    (B.card : ℝ) / Fintype.card Ω ≤ Real.exp (u-t) := by
  have hpos : (0:ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
  have hsum : (B.card : ℝ) * Real.exp t ≤ ∑ p : Ω, Real.exp (f p) := by
    calc
      _ = ∑ _p ∈ B, Real.exp t := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ B, Real.exp (f p) := Finset.sum_le_sum (fun p hp => Real.exp_le_exp.mpr (hB p hp))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => (Real.exp_pos _).le)
  rw [Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos _)).2
  calc
    _ = ((B.card : ℝ) * Real.exp t) / (Fintype.card Ω : ℝ) := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right hsum hpos).trans hmgf

/-- A multiplicative lower-tail estimate with an additive reserve. The inputs
are arbitrary weights in [0,1], sampled at distinct positions of one uniform permutation. -/
theorem withoutReplacement_lower_mass (w : V → ℝ) (h0 : ∀ v, 0 ≤ w v)
    (h1 : ∀ v, w v ≤ 1) (S : Finset V) (δ : ℝ) :
    (((Finset.univ : Finset (Equiv.Perm V)).filter
      (fun p => (∑ j ∈ S, w (p j)) ≤ (S.card : ℝ)*(populationMean w/2-δ))).card : ℝ) /
        Fintype.card (Equiv.Perm V) ≤ Real.exp (-(S.card : ℝ)*δ) := by
  have hp (v : V) : Real.exp (-w v) ≤ 1 + (-1/2)*w v := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w v))
      (show 0 ≤ 1 + (-1/2)*w v by linarith [h1 v])
    nlinarith only [h,mul_nonneg (h0 v) (sub_nonneg.mpr (h1 v))]
  have hu : populationMean (fun v => Real.exp (-w v)) ≤ Real.exp (-(populationMean w)/2) := by
    refine (mean_mono hp).trans ?_
    rw [mean_affine]
    linarith only [Real.add_one_le_exp (-(populationMean w)/2)]
  have hmgf := exp_sample_mgf (fun v => -w v) S _ hu
  let b := (S.card : ℝ)*(populationMean w/2-δ)
  have he := finite_exp_tail
    ((Finset.univ : Finset (Equiv.Perm V)).filter (fun p => (∑ j ∈ S, w (p j)) ≤ b))
    (fun p => ∑ j ∈ S, -w (p j)) _ (-b)
    (fun p hp => by rw [Finset.sum_neg_distrib]; exact neg_le_neg (Finset.mem_filter.mp hp).2) hmgf
  convert he using 2 <;> dsimp [b] <;> ring

private theorem exp_small_upper {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    Real.exp z ≤ 1+z+2*z^2 := by
  have hp : 0 < 1-z := by linarith
  have hden : 1-z ≤ (Real.exp z)⁻¹ := by
    rw [← Real.exp_neg]
    linarith only [Real.add_one_le_exp (-z)]
  have hex : Real.exp z * (1-z) ≤ 1 := by
    calc
      _ ≤ Real.exp z * (Real.exp z)⁻¹ := mul_le_mul_of_nonneg_left hden (Real.exp_pos _).le
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  by_contra hbad
  have hgt := mul_lt_mul_of_pos_right (lt_of_not_ge hbad) hp
  nlinarith only [hex, hgt, mul_nonneg (sq_nonneg z) (show 0 ≤ 1-2*z by linarith)]

/-- Upper additive concentration at a quadratic rate, sufficient for size
and degree inheritance. -/
theorem withoutReplacement_upper_additive (w : V → ℝ) (h0 : ∀ v, 0 ≤ w v)
    (h1 : ∀ v, w v ≤ 1) (S : Finset V) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (((Finset.univ : Finset (Equiv.Perm V)).filter
      (fun p => (S.card : ℝ)*(populationMean w+δ) ≤ ∑ j ∈ S, w (p j))).card : ℝ) /
        Fintype.card (Equiv.Perm V) ≤ Real.exp (-(S.card : ℝ)*δ^2/8) := by
  let t := δ/4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp (v : V) : Real.exp (t*w v) ≤ (1+2*t^2) + t*w v := by
    have z₀ := mul_nonneg ht (h0 v)
    have z₁ : t*w v ≤ t := by simpa using mul_le_mul_of_nonneg_left (h1 v) ht
    have hz := exp_small_upper z₀ (show t*w v ≤ 1/2 by dsimp [t] at *; linarith)
    have hz2 := pow_le_pow_left₀ z₀ z₁ 2
    linarith only [hz,hz2]
  have hu : populationMean (fun v => Real.exp (t*w v)) ≤ Real.exp (t*populationMean w+2*t^2) := by
    refine (mean_mono hp).trans ?_
    rw [mean_affine]
    linarith only [Real.add_one_le_exp (t*populationMean w+2*t^2)]
  have hmgf := exp_sample_mgf (fun v => t*w v) S _ hu
  let b := (S.card : ℝ)*(populationMean w+δ)
  have he := finite_exp_tail
    ((Finset.univ : Finset (Equiv.Perm V)).filter (fun p => b ≤ ∑ j ∈ S, w (p j)))
    (fun p => ∑ j ∈ S, t*w (p j)) _ (t*b)
    (fun p hp => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hp).2 ht) hmgf
  convert he using 2 <;> dsimp [b,t] <;> ring

/-- Lower additive concentration follows by complementing the weights. -/
theorem withoutReplacement_lower_additive (w : V → ℝ) (h0 : ∀ v, 0 ≤ w v)
    (h1 : ∀ v, w v ≤ 1) (S : Finset V) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (((Finset.univ : Finset (Equiv.Perm V)).filter
      (fun p => (∑ j ∈ S, w (p j)) ≤ (S.card : ℝ)*(populationMean w-δ))).card : ℝ) /
        Fintype.card (Equiv.Perm V) ≤ Real.exp (-(S.card : ℝ)*δ^2/8) := by
  let u := fun v => 1 + (-1)*w v
  have h := withoutReplacement_upper_additive u
    (fun v => by dsimp [u]; linarith [h1 v]) (fun v => by dsimp [u]; linarith [h0 v]) S δ hδ hδ1
  have hm : populationMean u = 1-populationMean w := by
    change populationMean (fun v => 1 + (-1)*w v) = _
    rw [mean_affine]
    ring
  have heq : (Finset.univ : Finset (Equiv.Perm V)).filter
      (fun p => (∑ j ∈ S, w (p j)) ≤ (S.card : ℝ)*(populationMean w-δ)) =
      Finset.univ.filter (fun p => (S.card : ℝ)*(populationMean u+δ) ≤ ∑ j ∈ S, u (p j)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm]
    have hu : (∑ j ∈ S, u (p j)) = (S.card : ℝ) - ∑ j ∈ S, w (p j) := by
      simp [u, Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [hu]
    constructor <;> intro hi <;> linarith only [hi]
  rw [heq]
  exact h

end
end DenseVTSpanning
