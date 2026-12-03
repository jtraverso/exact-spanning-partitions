module

public import SL_Permutation
public import SL_FiniteTails

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conditional probabilities on a fixed partial permutation. -/
def pinnedMass (D : Finset V) (t : Equiv.Perm V) (B : Equiv.Perm V → Prop) : ℝ :=
  (Fintype.card {p : Equiv.Perm V // Agrees D t p ∧ B p} : ℝ) /
    Fintype.card {p : Equiv.Perm V // Agrees D t p}

private theorem pinned_relaxation (D : Finset V) (t : Equiv.Perm V)
    (A : ℕ → Equiv.Perm V → Prop)
    (hstep : ∀ k a p, A k (pin p t a) → A (k+1) p) :
    pinnedMass D t (A 0) ≤
      (((Finset.univ : Finset (Equiv.Perm V)).filter (A D.card)).card : ℝ) /
        Fintype.card (Equiv.Perm V) := by
  classical
  have hp : 0 < Fintype.card {p : Equiv.Perm V // Agrees D t p} :=
    Fintype.card_pos_iff.mpr ⟨⟨t,fun _ _ => rfl⟩⟩
  unfold pinnedMass
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hp)
    (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm V)))).mpr
  have h := conditioned_event_relaxation D t A hstep
  rw [Fintype.card_subtype (A D.card)] at h
  rw [mul_comm (((Finset.univ : Finset (Equiv.Perm V)).filter (A D.card)).card : ℝ)]
  exact_mod_cast h

private theorem pinned_lower_transfer (D S : Finset V) (t : Equiv.Perm V)
    (w : V → ℝ) (h0 : ∀ v, 0 ≤ w v) (h1 : ∀ v, w v ≤ 1) (u : ℝ) :
    pinnedMass D t (fun p => (∑ x ∈ S, w (p x)) ≤ u-D.card) ≤
      (((Finset.univ : Finset (Equiv.Perm V)).filter
        (fun p => (∑ x ∈ S, w (p x)) ≤ u)).card : ℝ) / Fintype.card (Equiv.Perm V) := by
  let f (p : Equiv.Perm V) := ∑ x ∈ S, w (p x)
  let A (k : ℕ) (p : Equiv.Perm V) := f p ≤ u-D.card+k
  have hstep (k : ℕ) (a : V) (p : Equiv.Perm V) (hp : A k (pin p t a)) : A (k+1) p := by
    have h := (abs_le.mp (sample_sum_pin_dist S w h0 h1 p t a)).1
    change -1 ≤ f (pin p t a) - f p at h
    dsimp only [A] at hp ⊢
    push_cast
    linarith only [h,hp]
  simpa only [A,f,Nat.cast_zero,add_zero,sub_add_cancel] using pinned_relaxation D t A hstep

private theorem pinned_upper_transfer (D S : Finset V) (t : Equiv.Perm V)
    (w : V → ℝ) (h0 : ∀ v, 0 ≤ w v) (h1 : ∀ v, w v ≤ 1) (u : ℝ) :
    pinnedMass D t (fun p => u+D.card ≤ ∑ x ∈ S, w (p x)) ≤
      (((Finset.univ : Finset (Equiv.Perm V)).filter
        (fun p => u ≤ ∑ x ∈ S, w (p x))).card : ℝ) / Fintype.card (Equiv.Perm V) := by
  let f (p : Equiv.Perm V) := ∑ x ∈ S, w (p x)
  let A (k : ℕ) (p : Equiv.Perm V) := u+D.card-k ≤ f p
  have hstep (k : ℕ) (a : V) (p : Equiv.Perm V) (hp : A k (pin p t a)) : A (k+1) p := by
    have h := (abs_le.mp (sample_sum_pin_dist S w h0 h1 p t a)).2
    change f (pin p t a) - f p ≤ 1 at h
    dsimp only [A] at hp ⊢
    push_cast
    linarith only [h,hp]
  simpa only [A,f,Nat.cast_zero,sub_zero,add_sub_cancel_right] using pinned_relaxation D t A hstep

/-- Mass and additive tails for the entire sample, with the original population
mean. Each forced position costs one unit in the sum threshold. The forced
positions need not be distinct from the tested positions. -/
theorem full_sample_pinned_tails [Nonempty V] (D S : Finset V) (t : Equiv.Perm V)
    (w : V → ℝ) (h0 : ∀ v, 0 ≤ w v) (h1 : ∀ v, w v ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let f := fun (p : Equiv.Perm V) => ∑ x ∈ S, w (p x)
    pinnedMass D t (fun p => f p ≤ S.card*(populationMean w/2-δ)-D.card) ≤
        Real.exp (-(S.card : ℝ)*δ) ∧
    pinnedMass D t (fun p => S.card*(populationMean w+δ)+D.card ≤ f p) ≤
        Real.exp (-(S.card : ℝ)*δ^2/8) ∧
    pinnedMass D t (fun p => f p ≤ S.card*(populationMean w-δ)-D.card) ≤
        Real.exp (-(S.card : ℝ)*δ^2/8) := by
  exact ⟨(pinned_lower_transfer D S t w h0 h1 _).trans
      (withoutReplacement_lower_mass w h0 h1 S δ),
    (pinned_upper_transfer D S t w h0 h1 _).trans
      (withoutReplacement_upper_additive w h0 h1 S δ hδ hδ1),
    (pinned_lower_transfer D S t w h0 h1 _).trans
      (withoutReplacement_lower_additive w h0 h1 S δ hδ hδ1)⟩

end
end DenseVTSpanning.PermutationSampling
