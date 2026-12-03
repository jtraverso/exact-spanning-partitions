module

public import SL_PinCoarsening
public import SL_RankedWitness

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Freeze all the coordinates on which a test depends, prove its uniform
bound on each refined stratum, then average over their values. -/
private theorem freeze_witness {W : Type*} (D R : Finset V) (t : Equiv.Perm V)
    (w : Equiv.Perm V → W) (stable : ∀ u p, Agrees R u p → w p = w u)
    (E : W → Equiv.Perm V → Prop) (c : ℝ)
    (h : ∀ u, pinnedMass (D ∪ R) u (E (w u)) ≤ c) :
    pinnedMass D t (fun p => E (w p) p) ≤ c := by
  apply pinnedMass_coarsen D R t
  intro u _
  have he : (Finset.univ.filter (fun p => Agrees (D ∪ R) u p ∧ E (w p) p)) =
      Finset.univ.filter (fun p => Agrees (D ∪ R) u p ∧ E (w u) p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : Agrees (D ∪ R) u p
    · have hw := stable u p (fun x hx => hp x (Finset.mem_union_right _ hx))
      rw [hw]
    · simp [hp]
  have hu := h u
  unfold pinnedMass at hu ⊢
  simp only [Fintype.card_subtype] at hu ⊢
  rwa [he]

/-- Additive and relative concentration for an adaptive weight in [0,1].
Its centre is its actual population mean. Revealing the witness and its
boundary costs one unit per distinct pinned position. -/
theorem pinned_adaptive_witness_tails [Nonempty V] (D R S : Finset V) (t : Equiv.Perm V)
    (w : Equiv.Perm V → V → ℝ) (stable : ∀ u p, Agrees R u p → w p = w u)
    (h0 : ∀ p v, 0 ≤ w p v) (h1 : ∀ p v, w p v ≤ 1)
    (δ ρ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let f := fun p : Equiv.Perm V => ∑ x ∈ S, w p (p x)
    let μ := fun p => populationMean (w p)
    let j := ((D ∪ R).card : ℝ)
    pinnedMass D t (fun p => f p ≤ S.card*(μ p/2-ρ)-j) ≤ Real.exp (-(S.card : ℝ)*ρ) ∧
    pinnedMass D t (fun p => S.card*(μ p+δ)+j ≤ f p) ≤ Real.exp (-(S.card : ℝ)*δ^2/8) ∧
    pinnedMass D t (fun p => f p ≤ S.card*(μ p-δ)-j) ≤ Real.exp (-(S.card : ℝ)*δ^2/8) := by
  let J := D ∪ R
  let m (z : V → ℝ) (p : Equiv.Perm V) := ∑ x ∈ S, z (p x)
  refine ⟨freeze_witness D R t w stable
    (fun z p => m z p ≤ S.card*(populationMean z/2-ρ)-J.card) _ (fun u => ?_),
    freeze_witness D R t w stable
    (fun z p => S.card*(populationMean z+δ)+J.card ≤ m z p) _ (fun u => ?_),
    freeze_witness D R t w stable
    (fun z p => m z p ≤ S.card*(populationMean z-δ)-J.card) _ (fun u => ?_)⟩
  · exact (full_sample_pinned_tails J S u (w u) (h0 u) (h1 u) ρ hρ hρ1).1
  · exact (full_sample_pinned_tails J S u (w u) (h0 u) (h1 u) δ hδ hδ1).2.1
  · exact (full_sample_pinned_tails J S u (w u) (h0 u) (h1 u) δ hδ hδ1).2.2

private theorem witnessMass_mono (D : Finset V) (t : Equiv.Perm V)
    (A B : Equiv.Perm V → Prop) (h : ∀ p, A p → B p) :
    pinnedMass D t A ≤ pinnedMass D t B := by
  have hsub : Finset.univ.filter (fun p => Agrees D t p ∧ A p) ⊆
      Finset.univ.filter (fun p => Agrees D t p ∧ B p) := by
    intro p hp
    obtain ⟨hD,ha⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD,h p ha⟩
  unfold pinnedMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Fintype.card_subtype]
  exact_mod_cast Finset.card_le_card hsub

private theorem witnessMass_or (D : Finset V) (t : Equiv.Perm V) (A B : Equiv.Perm V → Prop) :
    pinnedMass D t (fun p => A p ∨ B p) ≤ pinnedMass D t A + pinnedMass D t B := by
  let E (b : Bool) := cond b A B
  have he : (fun p => A p ∨ B p) = (fun p => ∃ b, E b p) := by
    funext p
    apply propext
    constructor
    · rintro (ha|hb)
      · exact ⟨true,ha⟩
      · exact ⟨false,hb⟩
    · rintro ⟨b,hb⟩
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
  rw [he]
  simpa [E,Fintype.sum_bool,add_comm] using pinnedMass_union D t E

/-- The two estimates needed by rectangle reconstruction. Sizes use an
absolute error g/8 and masses compare the full mean against twice the
sample mean plus β/64. Both bounds are conditional on the original pins D. -/
theorem pinned_witness_comparison_failures [Nonempty V]
    (D R S : Finset V) (t : Equiv.Perm V)
    (w : Equiv.Perm V → V → ℝ) (stable : ∀ u p, Agrees R u p → w p = w u)
    (h0 : ∀ p v, 0 ≤ w p v) (h1 : ∀ p v, w p v ≤ 1)
    (g β : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : 0 ≤ β) (hb1 : β ≤ 1)
    (hs : 0 < S.card) (hcostg : ((D ∪ R).card : ℝ) ≤ S.card*(g/16))
    (hcostb : ((D ∪ R).card : ℝ) ≤ S.card*(β/256)) :
    let f := fun p : Equiv.Perm V => ∑ x ∈ S, w p (p x)
    let μ := fun p => populationMean (w p)
    pinnedMass D t (fun p => g/8 < |μ p - f p / S.card|) ≤ 2*Real.exp (-(S.card : ℝ)*g^2/2048) ∧
    pinnedMass D t (fun p => 2*(f p / S.card)+β/64 < μ p) ≤ Real.exp (-(S.card : ℝ)*β/256) := by
  let f (p : Equiv.Perm V) := ∑ x ∈ S, w p (p x)
  let μ (p : Equiv.Perm V) := populationMean (w p)
  let j : ℝ := (D ∪ R).card
  let s : ℝ := S.card
  have hs' : 0 < s := Nat.cast_pos.mpr hs
  change j ≤ s*(g/16) at hcostg
  change j ≤ s*(β/256) at hcostb
  let low (p : Equiv.Perm V) := f p ≤ s*(μ p-g/16)-j
  let high (p : Equiv.Perm V) := s*(μ p+g/16)+j ≤ f p
  let mass (p : Equiv.Perm V) := f p ≤ s*(μ p/2-β/256)-j
  have ht := pinned_adaptive_witness_tails D R S t w stable h0 h1 (g/16) (β/256)
    (by positivity) (by linarith) (by positivity) (by linarith)
  have ha : -(S.card : ℝ)*(g/16)^2/8 = -(S.card : ℝ)*g^2/2048 := by ring
  have hm : -(S.card : ℝ)*(β/256) = -(S.card : ℝ)*β/256 := by ring
  constructor
  · have hsub := witnessMass_mono D t (fun p => g/8 < |μ p-f p/s|) (fun p => low p ∨ high p)
      (fun p hbad => by
        by_cases hh : 0 ≤ μ p - f p/s
        · rw [abs_of_nonneg hh] at hbad
          have hh' := (div_lt_iff₀ hs').mp (show f p/s < μ p-g/8 by linarith only [hbad])
          left
          change f p ≤ s*(μ p-g/16)-j
          nlinarith only [hh',hcostg]
        · rw [abs_of_neg (lt_of_not_ge hh)] at hbad
          have hh' := (lt_div_iff₀ hs').mp (show μ p+g/8 < f p/s by linarith only [hbad])
          right
          change s*(μ p+g/16)+j ≤ f p
          nlinarith only [hh',hcostg])
    have h := (hsub.trans (witnessMass_or D t low high)).trans (add_le_add ht.2.2 ht.2.1)
    simpa only [ha,two_mul] using h
  · have hsub := witnessMass_mono D t (fun p => 2*(f p/s)+β/64 < μ p) mass
      (fun p hbad => by
        have hh := (div_lt_iff₀ hs').mp (show f p/s < μ p/2-β/128 by linarith only [hbad])
        change f p ≤ s*(μ p/2-β/256)-j
        nlinarith only [hh,hcostb])
    simpa only [hm] using hsub.trans ht.1

variable [LinearOrder V] [Nonempty V]

/-- Positions (possibly repeated) prescribe the rows of the score witness;
one further position prescribes the end of the population prefix. -/
def witnessPrefixAt {q : ℕ} (M : V → V → ℝ) (w : Fin q → V) (b : V)
    (p : Equiv.Perm V) : Finset V :=
  rankedPrefix Finset.univ (witnessSampleMean M (fun i => p (w i))) (p b)

def witnessPins {q : ℕ} (w : Fin q → V) (b : V) : Finset V :=
  insert b (Finset.univ.image w)

theorem witnessPins_card {q : ℕ} (w : Fin q → V) (b : V) :
    (witnessPins w b).card ≤ q+1 := by
  have hsize : (Finset.univ.image w).card ≤ q := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin q))) (f := w))
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hsize 1)

private theorem indicatorMean (B : Finset V) :
    populationMean (fun v => if v ∈ B then (1 : ℝ) else 0) = (B.card : ℝ) / Fintype.card V := by
  unfold populationMean
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun v => v ∈ B) = B := by ext; simp
  simp [h]

private theorem indicatorSam (B S : Finset V) (p : Equiv.Perm V) :
    (∑ x ∈ S, if p x ∈ B then (1 : ℝ) else 0) = ((S.image p ∩ B).card : ℝ) := by
  calc
    _ = ∑ y ∈ S.image p, if y ∈ B then (1 : ℝ) else 0 :=
      (Finset.sum_image (fun _ _ _ _ h => p.injective h)).symm
    _ = _ := by
      rw [← Finset.sum_filter]
      have h : (S.image p).filter (fun v => v ∈ B) = S.image p ∩ B := by ext; simp
      simp [h]

/-- Uniformly over every witness tuple, boundary and sign, the size of the
actual sampled prefix is close to its population size. D may consist of the
single mandatory-value position. The number of tests is exactly 2*s^(q+1). -/
theorem pinned_ranked_prefix_sizes (M : V → V → ℝ) (D S : Finset V) (t : Equiv.Perm V)
    (q : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    pinnedMass D t (fun p => ∃ i : ((Fin q → ↥S) × ↥S) × Bool,
      let w := fun a => (i.1.1 a).val
      let b := i.1.2.val
      let B := witnessPrefixAt M w b p
      let μ := (B.card : ℝ)/Fintype.card V
      let f := ((S.image p ∩ B).card : ℝ)
      let j := ((D ∪ witnessPins w b).card : ℝ)
      if i.2 then S.card*(μ+δ)+j ≤ f else f ≤ S.card*(μ-δ)-j) ≤
      ((2*S.card^(q+1) : ℕ) : ℝ) * Real.exp (-(S.card : ℝ)*δ^2/8) := by
  let I := ((Fin q → ↥S) × ↥S) × Bool
  let E (i : I) (p : Equiv.Perm V) :=
    let w := fun a => (i.1.1 a).val
    let b := i.1.2.val
    let B := witnessPrefixAt M w b p
    let μ := (B.card : ℝ)/Fintype.card V
    let f := ((S.image p ∩ B).card : ℝ)
    let j := ((D ∪ witnessPins w b).card : ℝ)
    if i.2 then S.card*(μ+δ)+j ≤ f else f ≤ S.card*(μ-δ)-j
  have each (i : I) : pinnedMass D t (E i) ≤ Real.exp (-(S.card : ℝ)*δ^2/8) := by
    obtain ⟨⟨ws,b⟩, sign⟩ := i
    let w := fun a => (ws a).val
    let P := witnessPrefixAt M w b.val
    let z (p : Equiv.Perm V) (v : V) := if v ∈ P p then (1 : ℝ) else 0
    have stable (u p : Equiv.Perm V) (hp : Agrees (witnessPins w b.val) u p) : z p = z u := by
      have hw : (fun a => p (w a)) = (fun a => u (w a)) :=
        funext (fun a => hp _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)))
      have hb := hp b.val (Finset.mem_insert_self _ _)
      have hP : P p = P u := by unfold P witnessPrefixAt; rw [hw,hb]
      funext v
      simp only [z,hP]
    have ht := pinned_adaptive_witness_tails D (witnessPins w b.val) S t z stable
      (fun p v => by dsimp only [z]; split <;> norm_num)
      (fun p v => by dsimp only [z]; split <;> norm_num) δ δ hδ hδ1 hδ hδ1
    cases sign
    · simpa only [E, Bool.false_eq_true, if_false, z, indicatorMean, indicatorSam, P, w]
        using ht.2.2
    · simpa only [E, if_true, z, indicatorMean, indicatorSam, P, w] using ht.2.1
  have h := (pinnedMass_union D t E).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i))
  have hI : Fintype.card I = 2*S.card^(q+1) := by simp [I, Fintype.card_fun, pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hI] using h

end
end DenseVTSpanning.PermutationSampling
