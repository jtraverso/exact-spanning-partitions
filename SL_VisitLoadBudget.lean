module

public import SL_SampledIndexLinkage

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- From the ordinary terminal bound and exact free share, a global component
order of at least 512 K / α⁶ pays K per terminal on the scale x² s. -/
theorem ordinary_visit_load_at_scale {α r x K ell s T : ℝ}
    (ha : 0 < α) (ha1 : α ≤ 1) (hr : 1 ≤ r) (hK : 0 ≤ K)
    (hell : 0 ≤ ell) (hs : 0 ≤ s) (hx : α*r/2 ≤ x)
    (hshare : ell/(16*r) ≤ s) (hload : T ≤ 6*r+2)
    (horder : 512*K/α^6 ≤ ell) : K*T ≤ x^2*s := by
  have hr0 : 0 < r := by linarith only [hr]
  have ha4 : α^4 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le ha1 4
  have ha62 : α^6 ≤ α^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha4 (sq_nonneg α)]
  have ord : 512*K ≤ ell*α^2 :=
    ((div_le_iff₀ (pow_pos ha 6)).mp horder).trans
      (mul_le_mul_of_nonneg_left ha62 hell)
  have share : ell ≤ s*(16*r) :=
    (div_le_iff₀ (by positivity : (0:ℝ) < 16*r)).mp hshare
  have density := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ α*r/2) hx 2
  have bound : T ≤ 8*r := by linarith only [hload, hr]
  nlinarith only [mul_le_mul_of_nonneg_left bound hK,
    mul_le_mul_of_nonneg_right ord hr0.le,
    mul_le_mul_of_nonneg_left share (mul_nonneg (sq_nonneg α) hr0.le),
    mul_le_mul_of_nonneg_right density hs]

/-- For the free sample S, terminal set T, and a family of distinct physical
visit ends in T, the two cardinality bounds required by the ordinary anchored
spanning router follow from one absolute sixth-power threshold. -/
theorem ordinary_visit_anchored_card_budgets : ∃ C : ℝ, 0 < C ∧
    ∀ {V I : Type*} [DecidableEq V] [Fintype I] (S T : Finset V)
      (_ends : I × Bool ↪ ↥T) (α r x ell : ℝ),
      0 < α → α ≤ 1 → 1 ≤ r → α*r/2 ≤ x → x ≤ 1 → 0 ≤ ell →
      ell/(16*r) ≤ S.card → (T.card:ℝ) ≤ 6*r+2 → C/α^6 ≤ ell →
      ((S ∪ T).card:ℝ) ≤ (1+narrowSampleGain x/8)*S.card ∧
      ((Fintype.card I-1:ℕ):ℝ) ≤ (narrowSampleGain x/2)^2*(S ∪ T).card/128 := by
  let K : ℝ := 512*(10240*32768)^2
  have hK : 0 < K := by norm_num [K]
  refine ⟨512*K, by positivity, ?_⟩
  intro V I _ _ S T ends α r x ell ha ha1 hr hx hx1 hell share load order
  classical
  have paid := ordinary_visit_load_at_scale ha ha1 hr hK.le hell
    (Nat.cast_nonneg S.card) hx share load order
  have budget : (T.card:ℝ) ≤ (narrowSampleGain x/2)^2*S.card/128 := by
    dsimp [K] at paid
    dsimp [narrowSampleGain]
    nlinarith only [paid]
  have hr0 : 0 < r := by linarith only [hr]
  have hx0 : 0 ≤ x := (by positivity : (0:ℝ) ≤ α*r/2).trans hx
  have g0 : 0 ≤ narrowSampleGain x := by dsimp [narrowSampleGain]; positivity
  have g1 : narrowSampleGain x ≤ 1 := by dsimp [narrowSampleGain]; linarith only [hx1]
  have small : (narrowSampleGain x)^2 ≤ narrowSampleGain x := by
    nlinarith only [mul_nonneg g0 (sub_nonneg.mpr g1)]
  have union : ((S ∪ T).card:ℝ) ≤ S.card+T.card := by
    exact_mod_cast Finset.card_union_le S T
  have sample : (S.card:ℝ) ≤ (S ∪ T).card := by
    exact_mod_cast Finset.card_le_card (Finset.subset_union_left : S ⊆ S ∪ T)
  have hcard : Fintype.card I ≤ T.card := by
    have inj : Function.Injective (fun i : I => ends (i,false)) :=
      fun _ _ h => congrArg Prod.fst (ends.injective h)
    simpa using Fintype.card_le_of_injective _ inj
  have visits : ((Fintype.card I-1:ℕ):ℝ) ≤ T.card := by
    exact_mod_cast (show Fintype.card I-1 ≤ T.card by omega)
  refine ⟨?_, visits.trans (budget.trans ?_)⟩
  · nlinarith only [union,budget,
      mul_le_mul_of_nonneg_right small (Nat.cast_nonneg S.card),
      mul_nonneg g0 (Nat.cast_nonneg S.card (α := ℝ))]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left sample (sq_nonneg (narrowSampleGain x/2))) (by norm_num)

/-- Before sampling one ordinary block, reserve all the terminals of all
components there. Their union, including one unit of rounding slack, fits
the cubic density budget at any fixed denominator K. -/
theorem ordinary_block_anchor_reservation {V I : Type*} [DecidableEq V] [Fintype I]
    (T : I → Finset V) (ell : I → ℕ) (n L r : ℕ) (α K : ℝ)
    (ha : 0 < α) (ha1 : α ≤ 1) (hK : 0 ≤ K) (hr : 1 ≤ r)
    (hrows : ∀ i, L ≤ ell i) (htotal : ∑ i, ell i ≤ n)
    (hload : ∀ i, (T i).card ≤ 6*r+2)
    (hL : 16*K/α^6 ≤ L) (hn : 16*K/α^6 ≤ n) :
    K * (((Finset.univ.biUnion T).card : ℝ)+1) ≤ α^3*r*n := by
  classical
  have cap : ∀ i, (T i).card ≤ 8*r := by intro i; have := hload i; omega
  have count : (Finset.univ.biUnion T).card ≤ Fintype.card I*(8*r) := by
    calc
      _ ≤ ∑ i, (T i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : I, 8*r := Finset.sum_le_sum (fun i _ => cap i)
      _ = _ := by simp
  have components : Fintype.card I*L ≤ n := by
    have both := (Finset.sum_le_sum (s := (Finset.univ : Finset I))
      (fun i _ => hrows i)).trans htotal
    simpa using both
  have ha3 : α^3 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le ha1 3
  have ha63 : α^6 ≤ α^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha3 (pow_nonneg ha.le 3)]
  have scaled (u : ℕ) (hu : 16*K/α^6 ≤ u) : 16*K ≤ (u:ℝ)*α^3 :=
    ((div_le_iff₀ (pow_pos ha 6)).mp hu).trans
      (mul_le_mul_of_nonneg_left ha63 (Nat.cast_nonneg u))
  have count' : ((Finset.univ.biUnion T).card:ℝ) ≤ (Fintype.card I:ℝ)*(8*r) := by
    exact_mod_cast count
  have components' : (Fintype.card I:ℝ)*L ≤ n := by exact_mod_cast components
  have bylayer : 16*K*(Fintype.card I) ≤ (n:ℝ)*α^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right (scaled L hL) (Nat.cast_nonneg (Fintype.card I)),
      mul_le_mul_of_nonneg_right components' (pow_nonneg ha.le 3)]
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have round : 16*K ≤ (n:ℝ)*α^3*r := by
    nlinarith only [scaled n hn, mul_le_mul_of_nonneg_left hr'
      (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg ha.le 3))]
  nlinarith only [mul_le_mul_of_nonneg_left count' hK,
    mul_le_mul_of_nonneg_right bylayer (Nat.cast_nonneg r),round,hK]

end
end DenseVTSpanning
