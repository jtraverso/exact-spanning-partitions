module

public import SL_PinCoarsening

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem pinnedMass_mono (D : Finset V) (t : Equiv.Perm V)
    (B C : Equiv.Perm V → Prop)
    (h : ∀ p, Agrees D t p → B p → C p) :
    pinnedMass D t B ≤ pinnedMass D t C := by
  classical
  have hsub : Finset.univ.filter (fun p => Agrees D t p ∧ B p) ⊆
      Finset.univ.filter (fun p => Agrees D t p ∧ C p) := by
    intro p hp
    obtain ⟨_, hD, hB⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD,h p hD hB⟩
  unfold pinnedMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Fintype.card_subtype]
  exact_mod_cast Finset.card_le_card hsub

private theorem pinnedMass_or (D : Finset V) (t : Equiv.Perm V) (B C : Equiv.Perm V → Prop) :
    pinnedMass D t (fun p => B p ∨ C p) ≤ pinnedMass D t B + pinnedMass D t C := by
  classical
  have hset : Finset.univ.filter (fun p => Agrees D t p ∧ (B p ∨ C p)) =
      Finset.univ.filter (fun p => Agrees D t p ∧ B p) ∪
        Finset.univ.filter (fun p => Agrees D t p ∧ C p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    tauto
  unfold pinnedMass
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Fintype.card_subtype, hset]
  exact_mod_cast Finset.card_union_le _ _

/-- A test may depend on the values at its marked positions. This includes
degrees of the sampled vertex at a marked position, and rows of fixed anchors
when the marked set is empty. The conclusion uses actual sample sums. -/
theorem pinned_adaptive_degree [Nonempty V] (D R S : Finset V) (t : Equiv.Perm V)
    (w : Equiv.Perm V → V → ℝ) (hstable : ∀ u p, Agrees R u p → w p = w u)
    (h0 : ∀ p v, 0 ≤ w p v) (h1 : ∀ p v, w p v ≤ 1)
    (a K : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hlo : ∀ u, a ≤ populationMean (w u)) (hhi : ∀ u, populationMean (w u) ≤ K*a)
    (hcost : ((D ∪ R).card : ℝ) ≤ S.card*(a/4)) :
    pinnedMass D t (fun p => (∑ x ∈ S, w p (p x)) < S.card*(a/2) ∨
      S.card*((K+1)*a) < ∑ x ∈ S, w p (p x)) ≤ 2*Real.exp (-(S.card : ℝ)*a^2/128) := by
  apply pinnedMass_coarsen D R t
  intro u _
  let J := D ∪ R
  let f (p : Equiv.Perm V) := ∑ x ∈ S, w u (p x)
  let low (p : Equiv.Perm V) := f p ≤ S.card*(populationMean (w u)-a/4)-J.card
  let high (p : Equiv.Perm V) := S.card*(populationMean (w u)+a/4)+J.card ≤ f p
  have hm (p : Equiv.Perm V) (hp : Agrees J u p) : w p = w u :=
    hstable u p (fun x hx => hp x (Finset.mem_union_right _ hx))
  have hlow : (S.card : ℝ)*(a/2) ≤ S.card*(populationMean (w u)-a/4)-J.card := by
    change (J.card : ℝ) ≤ (S.card : ℝ)*(a/4) at hcost
    nlinarith only [hcost,mul_le_mul_of_nonneg_left (hlo u) (Nat.cast_nonneg S.card : (0:ℝ)≤_)]
  have hhigh : (S.card : ℝ)*(populationMean (w u)+a/4)+J.card ≤ S.card*((K+1)*a) := by
    change (J.card : ℝ) ≤ (S.card : ℝ)*(a/4) at hcost
    nlinarith only [hcost,mul_le_mul_of_nonneg_left (hhi u) (Nat.cast_nonneg S.card : (0:ℝ)≤_),
      mul_nonneg (Nat.cast_nonneg S.card : (0:ℝ)≤_) ha]
  have hsub := pinnedMass_mono J u _ (fun p => low p ∨ high p)
    (fun p hp (hb : (∑ x ∈ S, w p (p x)) < S.card*(a/2) ∨
        S.card*((K+1)*a) < ∑ x ∈ S, w p (p x)) => by
      rw [hm p hp] at hb
      exact hb.imp (fun h => h.le.trans hlow) (fun h => hhigh.trans h.le))
  have ht := full_sample_pinned_tails J S u (w u) (h0 u) (h1 u) (a/4) (by positivity) (by linarith)
  have he : -(S.card : ℝ)*(a/4)^2/8 = -(S.card : ℝ)*a^2/128 := by ring
  have hb := (hsub.trans (pinnedMass_or J u low high)).trans (add_le_add ht.2.2 ht.2.1)
  simpa only [he,two_mul] using hb

/-- The same degree test simultaneously for all directed rows and anchors in
one layer. Its failure bound depends on the number of tests, not the host order. -/
theorem pinned_layer_degrees {I : Type*} [Fintype I] [Nonempty V]
    (D S : Finset V) (R : I → Finset V) (t : Equiv.Perm V)
    (w : I → Equiv.Perm V → V → ℝ)
    (hstable : ∀ i u p, Agrees (R i) u p → w i p = w i u)
    (h0 : ∀ i p v, 0 ≤ w i p v) (h1 : ∀ i p v, w i p v ≤ 1)
    (a K : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hlo : ∀ i u, a ≤ populationMean (w i u)) (hhi : ∀ i u, populationMean (w i u) ≤ K*a)
    (hcost : ∀ i, ((D ∪ R i).card : ℝ) ≤ S.card*(a/4)) :
    pinnedMass D t (fun p => ∃ i, (∑ x ∈ S, w i p (p x)) < S.card*(a/2) ∨
      S.card*((K+1)*a) < ∑ x ∈ S, w i p (p x)) ≤
        (Fintype.card I : ℝ)*(2*Real.exp (-(S.card : ℝ)*a^2/128)) := by
  let E (i : I) (p : Equiv.Perm V) := (∑ x ∈ S, w i p (p x)) < S.card*(a/2) ∨
      S.card*((K+1)*a) < ∑ x ∈ S, w i p (p x)
  have h (i : I) := pinned_adaptive_degree D (R i) S t (w i) (hstable i)
    (h0 i) (h1 i) a K ha ha1 (hlo i) (hhi i) (hcost i)
  have hall := (pinnedMass_union D t E).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hall

/-- Sampled incoming and outgoing rows and fixed anchors of a directed layer. The two
matrices can be a relation and its transpose after transporting a matched
pair pool to one index set. Anchor rows may have a different source type. -/
theorem pinned_graph_layer_degrees {A : Type*} [Fintype A] [Nonempty V]
    (D S : Finset V) (t : Equiv.Perm V) (M : Bool → V → V → ℝ)
    (anchor : Bool → A → V → ℝ) (a K : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hM0 : ∀ b v x, 0 ≤ M b v x) (hM1 : ∀ b v x, M b v x ≤ 1)
    (hA0 : ∀ b v x, 0 ≤ anchor b v x) (hA1 : ∀ b v x, anchor b v x ≤ 1)
    (hMlo : ∀ b v, a ≤ populationMean (M b v)) (hMhi : ∀ b v, populationMean (M b v) ≤ K*a)
    (hAlo : ∀ b v, a ≤ populationMean (anchor b v)) (hAhi : ∀ b v, populationMean (anchor b v) ≤ K*a)
    (hcost : (D.card : ℝ)+1 ≤ S.card*(a/4)) :
    let row := fun (p : Equiv.Perm V) (i : Bool × (↥S ⊕ A)) =>
      Sum.elim (fun v : ↥S => M i.1 (p v.val)) (anchor i.1) i.2
    pinnedMass D t (fun p => ∃ i, (∑ x ∈ S, row p i (p x)) < S.card*(a/2) ∨
      S.card*((K+1)*a) < ∑ x ∈ S, row p i (p x)) ≤
        4*((S.card : ℝ)+Fintype.card A)*Real.exp (-(S.card : ℝ)*a^2/128) := by
  classical
  let I := Bool × (↥S ⊕ A)
  let R (i : I) : Finset V := i.2.elim (fun v => {v.val}) (fun _ => ∅)
  let w (i : I) (p : Equiv.Perm V) : V → ℝ :=
    i.2.elim (fun v => M i.1 (p v.val)) (anchor i.1)
  have hs (i : I) (u p : Equiv.Perm V) (hp : Agrees (R i) u p) : w i p = w i u := by
    rcases i with ⟨b,v|v⟩
    · exact congrArg (M b) (hp v.val (Finset.mem_singleton_self _))
    · rfl
  have h0 (i : I) (p : Equiv.Perm V) (x : V) : 0 ≤ w i p x := by
    rcases i with ⟨b,v|v⟩
    · exact hM0 _ _ _
    · exact hA0 _ _ _
  have h1 (i : I) (p : Equiv.Perm V) (x : V) : w i p x ≤ 1 := by
    rcases i with ⟨b,v|v⟩
    · exact hM1 _ _ _
    · exact hA1 _ _ _
  have hlo (i : I) (p : Equiv.Perm V) : a ≤ populationMean (w i p) := by
    rcases i with ⟨b,v|v⟩
    · exact hMlo _ _
    · exact hAlo _ _
  have hhi (i : I) (p : Equiv.Perm V) : populationMean (w i p) ≤ K*a := by
    rcases i with ⟨b,v|v⟩
    · exact hMhi _ _
    · exact hAhi _ _
  have hc (i : I) : ((D ∪ R i).card : ℝ) ≤ S.card*(a/4) := by
    apply le_trans _ hcost
    rcases i with ⟨b,v|v⟩
    · change ((D ∪ {v.val}).card : ℝ) ≤ (D.card : ℝ)+1
      exact_mod_cast (show (D ∪ {v.val}).card ≤ D.card+1 by
        simpa only [Finset.card_singleton] using Finset.card_union_le D {v.val})
    · change ((D ∪ ∅).card : ℝ) ≤ (D.card : ℝ)+1
      simp
  have h := pinned_layer_degrees D S R t w hs h0 h1 a K ha ha1 hlo hhi hc
  have hn : Fintype.card I = 2*(S.card+Fintype.card A) := by simp [I]
  rw [hn, Nat.cast_mul, Nat.cast_add] at h
  refine h.trans_eq ?_
  norm_num <;> ring

end
end DenseVTSpanning.PermutationSampling
