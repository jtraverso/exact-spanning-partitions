module

public import SL_F03Statements

@[expose] public section

namespace DenseVTSpanning

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Scalar form of Christoph–Hunter–Sudakov, Lemma 5.1, at ε = 1/8.
The scale in this estimate has no dependence on the number of blocks. -/
theorem chs_cut_scale {A d k s e : ℝ}
    (hAd : A ≤ d) (hd : 0 ≤ d) (hk : 0 ≤ k) (hkd : k ≤ d) (hks : k ≤ s)
    (hcut : min (d * s / 4) (d ^ 2 / 80) ≤ e) : A * k / 80 ≤ e := by
  apply le_trans _ hcut
  apply le_min
  · nlinarith [mul_nonneg (sub_nonneg.mpr hAd) hk,
      mul_nonneg hd (sub_nonneg.mpr hks), mul_nonneg hd hk]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hAd) hk,
      mul_nonneg hd (sub_nonneg.mpr hkd)]

/-- Once the sheet partition has been projected, the published smaller-side
boundary of its represented blocks implies the frozen cut predicate. -/
theorem truncatedCuts_of_chs {n d : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    {P : Partition n} (hr : 0 < P.r) (hAd : α * (n : ℝ) ≤ (d : ℝ))
    (hdeg : ∀ u, CoreDegree G P u ≤ d)
    (hchs : ∀ (x : V n × Bool) (S : Finset (V n × Bool)),
      let B := Finset.univ.filter (SameLift P x)
      let T := B \ S
      let mass := ((S.product T).filter (fun xy => LiftAdj G xy.1 xy.2)).card
      S ⊆ B → min ((d : ℝ) * ((min S.card T.card : ℕ) : ℝ) / 4)
        ((d : ℝ) ^ 2 / 80) ≤ (mass : ℝ)) :
    TruncatedCuts α (1 / 80) G P := by
  classical
  intro x S B T m hS
  let k := min (CoreDegree G P x.1) (min S.card T.card)
  have hkd : k ≤ d := le_trans (min_le_left _ _) (hdeg x.1)
  have hks : k ≤ min S.card T.card := min_le_right _ _
  have hbase : (α * (n : ℝ)) * (k : ℝ) / 80 ≤ (m : ℝ) :=
    chs_cut_scale hAd (by positivity) (by positivity)
      (by exact_mod_cast hkd) (by exact_mod_cast hks) (hchs x S hS)
  have hr1 : (1 : ℝ) ≤ (P.r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr)
  have hsqrt : 1 ≤ Real.sqrt (P.r : ℝ) := by
    simpa using Real.sqrt_le_sqrt hr1
  change 1 / 80 * α * (n : ℝ) * (k : ℝ) ≤ Real.sqrt (P.r : ℝ) * (m : ℝ)
  have hm : (0 : ℝ) ≤ m := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) hm]

/-- A positive frozen cut bound and positive core degree force connectivity
inside every individual lifted block, in exactly the relation of Admissible. -/
theorem sameLift_reachable_of_truncatedCuts {n : ℕ} {α c : ℝ}
    {G : SimpleGraph (V n)} {P : Partition n}
    (hn : 0 < n) (hα : 0 < α) (hc : 0 < c)
    (hd : ∀ u, 0 < CoreDegree G P u) (hcut : TruncatedCuts α c G P)
    (x y : V n × Bool) (hxy : SameLift P x y) :
    Relation.ReflTransGen (fun a b => SameLift P a b ∧ LiftAdj G a b) x y := by
  classical
  let R : (V n × Bool) → (V n × Bool) → Prop :=
    fun a b => SameLift P a b ∧ LiftAdj G a b
  let B := Finset.univ.filter (SameLift P x)
  let S := B.filter (fun z => Relation.ReflTransGen R x z)
  let T := B \ S
  have hSB : S ⊆ B := Finset.filter_subset _ _
  have hxx : SameLift P x x := ⟨rfl, fun _ => Iff.rfl⟩
  have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxx⟩
  have hx : x ∈ S := Finset.mem_filter.mpr ⟨hxB, Relation.ReflTransGen.refl⟩
  by_contra hreach
  have hyB : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  have hyS : y ∉ S := fun hy => hreach (Finset.mem_filter.mp hy).2
  have hy : y ∈ T := Finset.mem_sdiff.mpr ⟨hyB, hyS⟩
  have hempty :
      (S.product T).filter (fun xy => LiftAdj G xy.1 xy.2) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzST, hadj⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hzST
    obtain ⟨haB, hxa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbB, hbS⟩ := Finset.mem_sdiff.mp hb
    have h1 : SameLift P x z.1 := (Finset.mem_filter.mp haB).2
    have h2 : SameLift P x z.2 := (Finset.mem_filter.mp hbB).2
    have hab : SameLift P z.1 z.2 :=
      ⟨h1.1.symm.trans h2.1, fun hp => (h1.2 hp).symm.trans (h2.2 hp)⟩
    exact hbS (Finset.mem_filter.mpr ⟨hbB, hxa.tail (show R z.1 z.2 from ⟨hab, hadj⟩)⟩)
  have hmass := hcut x S hSB
  change c * α * (n : ℝ) *
      ((min (CoreDegree G P x.1) (min S.card T.card) : ℕ) : ℝ) ≤
      Real.sqrt (P.r : ℝ) *
        ((((S.product T).filter (fun xy => LiftAdj G xy.1 xy.2)).card : ℕ) : ℝ) at hmass
  rw [hempty] at hmass
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hmass
  have hspos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  have htpos : 0 < T.card := Finset.card_pos.mpr ⟨y, hy⟩
  have hk : 0 < min (CoreDegree G P x.1) (min S.card T.card) :=
    lt_min (hd x.1) (lt_min hspos htpos)
  exact (not_lt_of_ge hmass) (by positivity)

end

end DenseVTSpanning
