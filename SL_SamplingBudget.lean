module

public import SL_Simultaneous

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem count_as_sum {X : Type*} [Fintype X] (B : X → Prop) [DecidablePred B] :
    Fintype.card {x : X // B x} = ∑ x, if B x then (1 : ℕ) else 0 := by
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

/-- Each bad sample of size s is counted once at each of its s elements. -/
theorem sized_sample_incidences (s : ℕ) (B : Finset V → Prop) :
    (∑ v : V, Fintype.card {t : SizedBlockSubset V s // B t.val ∧ v ∈ t.val}) =
      s * Fintype.card {t : SizedBlockSubset V s // B t.val} := by
  classical
  have counts (v : V) :
      Fintype.card {t : SizedBlockSubset V s // B t.val ∧ v ∈ t.val} =
        ∑ t : SizedBlockSubset V s, if B t.val ∧ v ∈ t.val then 1 else 0 :=
    count_as_sum (fun t : SizedBlockSubset V s => B t.val ∧ v ∈ t.val)
  rw [Finset.sum_congr rfl (fun v _ => counts v), Finset.sum_comm,
    count_as_sum (fun t : SizedBlockSubset V s => B t.val), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : B t.val
  · simp only [ht, true_and, if_true, mul_one]
    rw [← Finset.sum_filter]
    have h : Finset.univ.filter (fun v => v ∈ t.val) = t.val := by ext; simp
    simp [h, t.property]
  · simp [ht]

/-- A uniform bound for the one-value conditional failure probabilities implies
the same bound for the ordinary sample, including a full-population sample. -/
theorem sized_sample_bound_of_inclusions (s : ℕ) (hs : 0 < s) (B : Finset V → Prop)
    (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ v : V,
      (Fintype.card {t : SizedBlockSubset V s // B t.val ∧ v ∈ t.val} : ℝ) /
        Fintype.card {t : SizedBlockSubset V s // v ∈ t.val} ≤ b) :
    (Fintype.card {t : SizedBlockSubset V s // B t.val} : ℝ) /
      Fintype.card (SizedBlockSubset V s) ≤ b := by
  classical
  let T := SizedBlockSubset V s
  have den (v : V) :
      (Fintype.card {t : T // B t.val ∧ v ∈ t.val} : ℝ) ≤
        b * Fintype.card {t : T // v ∈ t.val} := by
    by_cases hv : 0 < Fintype.card {t : T // v ∈ t.val}
    · exact (div_le_iff₀ (Nat.cast_pos.mpr hv)).mp (h v)
    · have hz : Fintype.card {t : T // v ∈ t.val} = 0 := Nat.eq_zero_of_not_pos hv
      have hle := Fintype.card_le_of_injective
        (fun t : {t : T // B t.val ∧ v ∈ t.val} => (⟨t.val, t.property.2⟩ : {t : T // v ∈ t.val}))
        (by
          intro x y hxy
          exact Subtype.ext (congrArg (fun z : {t : T // v ∈ t.val} => z.val) hxy))
      have hn : Fintype.card {t : T // B t.val ∧ v ∈ t.val} = 0 := by omega
      simp [hn, hz]
  have hall : (∑ v : V, Fintype.card {t : T // v ∈ t.val}) = s * Fintype.card T := by
    simpa [T] using sized_sample_incidences (V := V) s (fun _ => True)
  have hsums := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => den v)
  rw [← Finset.mul_sum] at hsums
  have hbadR : (∑ v : V, (Fintype.card {t : T // B t.val ∧ v ∈ t.val} : ℝ)) =
      (s : ℝ) * Fintype.card {t : T // B t.val} := by exact_mod_cast sized_sample_incidences s B
  have hallR : (∑ v : V, (Fintype.card {t : T // v ∈ t.val} : ℝ)) =
      (s : ℝ) * Fintype.card T := by exact_mod_cast hall
  rw [hbadR, hallR, mul_left_comm b] at hsums
  have hle := (le_of_mul_le_mul_left hsums (Nat.cast_pos.mpr hs))
  by_cases hT : 0 < Fintype.card T
  · exact (div_le_iff₀ (Nat.cast_pos.mpr hT)).mpr hle
  · have hz : Fintype.card T = 0 := Nat.eq_zero_of_not_pos hT
    change _ / (Fintype.card T : ℝ) ≤ b
    simpa [hz] using hb

/-- Only the inclusion-conditional graph estimates need to be proved for each group. -/
theorem simultaneous_unequal_samples_of_inclusions {I : Type*} [Fintype I]
    (sizes : I → ℕ) (bad : I → Finset V → Prop)
    (htotal : ∑ i, sizes i = Fintype.card V)
    (κ : ℝ) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hs : ∀ i, (2/κ) * Real.log (8/κ) ≤ (sizes i : ℝ))
    (hcond : ∀ i (v : V),
      (Fintype.card {t : SizedBlockSubset V (sizes i) // bad i t.val ∧ v ∈ t.val} : ℝ) /
        Fintype.card {t : SizedBlockSubset V (sizes i) // v ∈ t.val} ≤ Real.exp (-(κ * (sizes i : ℝ)))) :
    ∃ W : I → Finset V, (∀ i, (W i).card = sizes i ∧ ¬ bad i (W i)) ∧
      ∀ v, ∃! i, v ∈ W i := by
  apply simultaneous_unequal_samples sizes bad htotal κ hk hk1 hs _ hcond
  intro i
  have hlog : 0 < Real.log (8/κ) := Real.log_pos ((lt_div_iff₀ hk).mpr (by linarith))
  have hpos : (0 : ℝ) < sizes i := lt_of_lt_of_le (mul_pos (by positivity) hlog) (hs i)
  exact sized_sample_bound_of_inclusions _ (Nat.cast_pos.mp hpos) _ _ (Real.exp_pos _).le (hcond i)

/-- Absorb the union over K*s^d ranked witness choices into half the original
exponential rate. The threshold is explicit and independent of the population size. -/
theorem ranked_union_exponential_budget (K h s : ℝ) (d : ℕ)
    (hK : 0 < K) (hh : 0 < h) (hs : 0 < s) (hd : 0 < d)
    (hsize : Real.log K + d * Real.log (4*d/h) ≤ h*s/4) :
    K * s^d * Real.exp (-(h*s)) ≤ Real.exp (-(h*s/2)) := by
  let u := 4 * (d : ℝ) / h
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hu : 0 < u := by dsimp [u]; positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs hu)
  rw [Real.log_div hs.ne' hu.ne'] at hlog
  have hscaled := mul_le_mul_of_nonneg_left hlog hd'.le
  have hid : (d : ℝ) * (s / u - 1) = h*s/4 - d := by
    dsimp [u]
    field_simp [hh.ne', hd'.ne'] <;> ring
  rw [hid] at hscaled
  change Real.log K + d * Real.log u ≤ h*s/4 at hsize
  have hex : Real.log K + (d : ℝ)*Real.log s + -(h*s) ≤ -(h*s/2) := by
    linarith only [hsize, hscaled, hd'.le]
  have hp := Real.exp_le_exp.mpr hex
  simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log hK, Real.exp_log hs] using hp

end
end DenseVTSpanning.PermutationSampling
