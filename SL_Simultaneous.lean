module

public import SL_BlockUniform
public import SL_PermutationLoads

@[expose] public section

/-! Simultaneous samples of arbitrary prescribed, possibly unequal sizes. -/

namespace DenseVTSpanning.PermutationSampling

open scoped BigOperators Classical
noncomputable section

variable {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G]

/-- Probability of a predicate on the image of a fixed block under a uniform permutation. -/
def imageSampleMass (D : Finset V) (B : Finset V → Prop)
    [DecidablePred (fun p : Equiv.Perm V => B (D.image p))] : ℝ :=
  (Fintype.card {p : Equiv.Perm V // B (D.image p)} : ℝ) / Fintype.card (Equiv.Perm V)

private theorem sum_unique_block (D : G → Finset V) (a : V) (g : G) (hg : a ∈ D g)
    (hu : ∀ j, a ∈ D j → j = g) (f : G → ℝ) :
    (∑ j, if a ∈ D j then f j else 0) = f g := by
  classical
  rw [Finset.sum_eq_single g]
  · simp [hg]
  · intro j _ hj
    exact if_neg (fun h => hj (hu j h))
  · simp

private theorem block_fractions (D : G → Finset V) (hpart : ∀ a, ∃! g, a ∈ D g) :
    (∑ g, (D g).card / (Fintype.card V : ℝ)) ≤ 1 := by
  classical
  have row (g : G) : ((D g).card : ℝ) = ∑ a : V, if a ∈ D g then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have h : Finset.univ.filter (fun a => a ∈ D g) = D g := by ext; simp
    simp [h]
  have col (a : V) : (∑ g, if a ∈ D g then (1 : ℝ) else 0) = 1 := by
    obtain ⟨g, hg, hu⟩ := hpart a
    exact sum_unique_block D a g hg hu (fun _ => 1)
  have hsum : (∑ g, ((D g).card : ℝ)) = Fintype.card V := by
    simp_rw [row]
    rw [Finset.sum_comm]
    simp [col]
  rw [← Finset.sum_div, hsum]
  by_cases h : (Fintype.card V : ℝ) = 0 <;> simp [h]

/-- The displayed logarithmic size threshold pays for the total weight at each
position and each population value. -/
theorem group_size_pays_load {κ s : ℝ} (hκ : 0 < κ)
    (hs : (2 / κ) * Real.log (8 / κ) ≤ s) : Real.exp (-(κ*s/2)) ≤ κ/8 := by
  have hmul := mul_le_mul_of_nonneg_left hs hκ.le
  have hid : κ * ((2/κ) * Real.log (8/κ)) = 2 * Real.log (8/κ) := by
    field_simp [hκ.ne'] <;> ring
  rw [hid] at hmul
  have hbig : 8/κ ≤ Real.exp (κ*s/2) := (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
  have h := (div_le_iff₀ hκ).mp hbig
  rw [Real.exp_neg, ← one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<8)).mpr
  linarith only [h, mul_comm κ (Real.exp (κ*s/2))]

/-- If each unordered block sample has exponentially small bad probability,
even after fixing the inclusion of a value, all blocks can simultaneously be
made good. The joint-mass hypothesis is the inclusion bound in multiplied form. -/
theorem simultaneous_block_sampling_joint
    (D : G → Finset V) (bad : G → Finset V → Prop)
    (hpart : ∀ a, ∃! g, a ∈ D g) (κ : ℝ) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hsize : ∀ g, Real.exp (-(κ * ((D g).card : ℝ) / 2)) ≤ κ / 8)
    (hbad : ∀ g, imageSampleMass (D g) (bad g) ≤ Real.exp (-(κ * ((D g).card : ℝ))))
    (hjoint : ∀ g v, imageSampleMass (D g) (fun S => bad g S ∧ v ∈ S) ≤
      Real.exp (-(κ * ((D g).card : ℝ))) * ((D g).card / (Fintype.card V : ℝ))) :
    ∃ p : Equiv.Perm V,
      (∀ g, ((D g).image p).card = (D g).card ∧ ¬ bad g ((D g).image p)) ∧
      (∀ v, ∃! g, v ∈ (D g).image p) := by
  classical
  let E (g : G) := Finset.univ.filter (fun a : BlockAssignment (D g) => bad g (blockValues a))
  let I := Sigma (fun g => ↥(E g))
  let dom (i : I) := D i.1
  let val (i : I) := blockRepresentative i.2.val
  let C (g : G) := Real.exp (κ * ((D g).card : ℝ) / 2)
  let m (g : G) (a : BlockAssignment (D g)) :=
    (Fintype.card {p : Equiv.Perm V // Agrees (D g) (blockRepresentative a) p} : ℝ) /
      Fintype.card (Equiv.Perm V)
  let x (i : I) := C i.1 * m i.1 i.2.val
  let U := κ / 8
  have cpos (g : G) : 0 < C g := Real.exp_pos _
  have mnon (g : G) (a : BlockAssignment (D g)) : 0 ≤ m g a := by dsimp [m]; positivity
  have xnon (i : I) : 0 ≤ x i := mul_nonneg (cpos _).le (mnon _ _)
  have cdecay (g : G) : C g * Real.exp (-(κ * ((D g).card : ℝ))) ≤ U := by
    calc
      _ = Real.exp (-(κ * ((D g).card : ℝ) / 2)) := by
        unfold C
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := hsize g
  have weighted_bad (g : G) : C g * (∑ a ∈ E g, m g a) ≤ U := by
    have hm : (∑ a ∈ E g, m g a) = imageSampleMass (D g) (bad g) := block_bad_mass _ _
    rw [hm]
    exact (mul_le_mul_of_nonneg_left (hbad g) (cpos g).le).trans (cdecay g)
  have half (i : I) : x i ≤ 1/2 := by
    have h := Finset.single_le_sum (f := m i.1) (fun a _ => mnon _ a) i.2.property
    have h' := (mul_le_mul_of_nonneg_left h (cpos i.1).le).trans (weighted_bad i.1)
    change C i.1 * m i.1 i.2.val ≤ 1/2
    change C i.1 * m i.1 i.2.val ≤ κ/8 at h'
    linarith
  have hpos (v : V) : (∑ i ∈ Finset.univ.filter (fun i => v ∈ dom i), x i) ≤ U := by
    obtain ⟨g, hg, hu⟩ := hpart v
    calc
      _ = ∑ j, if v ∈ D j then C j * (∑ a ∈ E j, m j a) else 0 := by
        rw [Finset.sum_filter, Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hv : v ∈ D j
        · simp only [dom, x, hv, if_true, ← Finset.mul_sum]
          rw [Finset.sum_coe_sort]
        · simp [dom, hv]
      _ = C g * (∑ a ∈ E g, m g a) := sum_unique_block D v g hg hu _
      _ ≤ U := weighted_bad g
  have vals (i : I) : (dom i).image (val i) = blockValues i.2.val := by
    have h : blockRestriction (D i.1) (val i) = i.2.val :=
      (agrees_blockRepresentative_iff i.2.val (val i)).mp (fun _ _ => rfl)
    exact (blockValues_restriction (D i.1) (val i)).symm.trans (congrArg blockValues h)
  have weighted_joint (g : G) (v : V) :
      C g * (∑ a ∈ (E g).filter (fun a => v ∈ blockValues a), m g a) ≤
        U * ((D g).card / (Fintype.card V : ℝ)) := by
    have hm : (∑ a ∈ (E g).filter (fun a => v ∈ blockValues a), m g a) =
        imageSampleMass (D g) (fun S => bad g S ∧ v ∈ S) := block_bad_value_mass _ _ _
    rw [hm]
    calc
      _ ≤ C g * (Real.exp (-(κ * ((D g).card : ℝ))) * ((D g).card / (Fintype.card V : ℝ))) :=
        mul_le_mul_of_nonneg_left (hjoint g v) (cpos g).le
      _ = _ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (cdecay g) (by positivity)
  have hval (v : V) : (∑ i ∈ Finset.univ.filter (fun i => v ∈ (dom i).image (val i)), x i) ≤ U := by
    calc
      _ = ∑ g, C g * (∑ a ∈ (E g).filter (fun a => v ∈ blockValues a), m g a) := by
        rw [Finset.sum_filter, Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro g _
        simp only [vals, x, Finset.sum_filter, Finset.mul_sum]
        calc
          _ = ∑ a ∈ E g, if v ∈ blockValues a then C g * m g a else 0 :=
            Finset.sum_coe_sort (E g) (fun a => if v ∈ blockValues a then C g * m g a else 0)
          _ = _ := Finset.sum_congr rfl (fun a _ => by by_cases ha : v ∈ blockValues a <;> simp [ha])
      _ ≤ ∑ g, U * ((D g).card / (Fintype.card V : ℝ)) := Finset.sum_le_sum (fun g _ => weighted_joint g v)
      _ = U * (∑ g, (D g).card / (Fintype.card V : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ U := by simpa only [mul_one] using
                    mul_le_mul_of_nonneg_left (block_fractions D hpart) (show 0 ≤ U by dsimp [U]; positivity)
  obtain ⟨p, hp⟩ := permutation_avoidance_of_bounded_loads dom val x κ U
    (by dsimp [U]; positivity) le_rfl xnon half (fun _ => rfl) hpos hval
  refine ⟨p, ?_, ?_⟩
  · intro g
    refine ⟨Finset.card_image_of_injective _ p.injective, ?_⟩
    intro hfail
    let a := blockRestriction (D g) p
    have ha : a ∈ E g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [a, blockValues_restriction] using hfail⟩
    exact hp (⟨g, ⟨a, ha⟩⟩ : I) ((agrees_blockRepresentative_iff a p).mpr rfl)
  · intro v
    obtain ⟨g, hg, hu⟩ := hpart (p.symm v)
    have hin (j : G) : v ∈ (D j).image p ↔ p.symm v ∈ D j := by
      constructor
      · intro hv
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hv
        simpa only [← he, p.symm_apply_apply] using ha
      · intro hv
        exact Finset.mem_image.mpr ⟨p.symm v, hv, p.apply_symm_apply v⟩
    exact ⟨g, (hin g).2 hg, fun j hj => hu j ((hin j).1 hj)⟩

/-- The single-value conditional probability and logarithmic size hypotheses
give an exact partition by simultaneously good block images. -/
theorem simultaneous_block_sampling
    (D : G → Finset V) (bad : G → Finset V → Prop)
    (hpart : ∀ a, ∃! g, a ∈ D g) (κ : ℝ) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hs : ∀ g, (2/κ) * Real.log (8/κ) ≤ ((D g).card : ℝ))
    (hbad : ∀ g, imageSampleMass (D g) (bad g) ≤ Real.exp (-(κ * ((D g).card : ℝ))))
    (hcond : ∀ g v, imageSampleMass (D g) (fun S => bad g S ∧ v ∈ S) /
      imageSampleMass (D g) (fun S => v ∈ S) ≤ Real.exp (-(κ * ((D g).card : ℝ)))) :
    ∃ p : Equiv.Perm V,
      (∀ g, ((D g).image p).card = (D g).card ∧ ¬ bad g ((D g).image p)) ∧
      (∀ v, ∃! g, v ∈ (D g).image p) := by
  have hsize (g : G) := group_size_pays_load hk (hs g)
  apply simultaneous_block_sampling_joint D bad hpart κ hk hk1 hsize hbad
  intro g v
  have hm : imageSampleMass (D g) (fun S => v ∈ S) = (D g).card / (Fintype.card V : ℝ) :=
    block_value_marginal (D g) v
  have hcard : 0 < (D g).card := by
    by_contra! hz
    have heq : (D g).card = 0 := by omega
    have h := hsize g
    simp only [heq, Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero] at h
    linarith
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hpos : 0 < imageSampleMass (D g) (fun S => v ∈ S) := by
    rw [hm]
    exact div_pos (Nat.cast_pos.mpr hcard) (Nat.cast_pos.mpr hv)
  have h := (div_le_iff₀ hpos).mp (hcond g v)
  rwa [hm] at h

/-- Uniform unordered subsets with the given sizes and their one-value
conditionals suffice, without any restriction on the number of blocks. -/
theorem simultaneous_unequal_samples (sizes : G → ℕ) (bad : G → Finset V → Prop)
    (htotal : ∑ g, sizes g = Fintype.card V)
    (κ : ℝ) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hs : ∀ g, (2/κ) * Real.log (8/κ) ≤ (sizes g : ℝ))
    (hbad : ∀ g, (Fintype.card {t : SizedBlockSubset V (sizes g) // bad g t.val} : ℝ) /
       Fintype.card (SizedBlockSubset V (sizes g)) ≤ Real.exp (-(κ * (sizes g : ℝ))))
    (hcond : ∀ g (v : V),
      (Fintype.card {t : SizedBlockSubset V (sizes g) // bad g t.val ∧ v ∈ t.val} : ℝ) /
        Fintype.card {t : SizedBlockSubset V (sizes g) // v ∈ t.val} ≤ Real.exp (-(κ * (sizes g : ℝ)))) :
    ∃ W : G → Finset V, (∀ g, (W g).card = sizes g ∧ ¬ bad g (W g)) ∧
      ∀ v, ∃! g, v ∈ W g := by
  classical
  let e : (Σ g, Fin (sizes g)) ≃ V := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, htotal])
  let D (g : G) := Finset.univ.image (fun t : Fin (sizes g) => e ⟨g,t⟩)
  have hD (g : G) : (D g).card = sizes g := by
    have hinj : Function.Injective (fun t : Fin (sizes g) => e ⟨g,t⟩) := by
      intro a b h
      exact Fin.ext (congrArg (fun z : Σ j, Fin (sizes j) => z.2.val) (e.injective h))
    simp [D, Finset.card_image_of_injective _ hinj]
  have hpart (v : V) : ∃! g, v ∈ D g := by
    refine ⟨(e.symm v).1, Finset.mem_image.mpr ⟨(e.symm v).2, Finset.mem_univ _, e.apply_symm_apply v⟩, ?_⟩
    intro g hg
    obtain ⟨t, _, he⟩ := Finset.mem_image.mp hg
    exact congrArg Sigma.fst (e.injective (he.trans (e.apply_symm_apply v).symm))
  have hp0 : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm V)).ne'
  obtain ⟨p, hgood, hcover⟩ := simultaneous_block_sampling D bad hpart κ hk hk1
    (fun g => by simpa only [hD] using hs g) (fun g => by
      unfold imageSampleMass
      rw [block_uniform_subset_mass (D g) (bad g), hD g]
      exact hbad g)
    (fun g v => by
      unfold imageSampleMass
      rw [div_div_div_cancel_right₀ hp0, block_uniform_containing_mass (D g) (bad g) v, hD g]
      exact hcond g v)
  exact ⟨fun g => (D g).image p, fun g => ⟨(hgood g).1.trans (hD g), (hgood g).2⟩, hcover⟩

end

end DenseVTSpanning.PermutationSampling
