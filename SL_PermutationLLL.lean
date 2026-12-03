module

public import SL_Lopsided
public import SL_Permutation

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
open PermutationSampling
noncomputable section

private theorem uniform_event_mass {Ω : Type*} [Fintype Ω] (B : Ω → Prop) :
    (∑ a : Ω, if B a then (1 : ℝ) / Fintype.card Ω else 0) =
      Fintype.card {a : Ω // B a} / (Fintype.card Ω : ℝ) := by
  classical
  rw [← Finset.sum_filter, Fintype.card_subtype]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- A nonempty set of permutations avoids every canonical bad event when the
asymmetric local-lemma budget holds on its actual conflict graph. -/
theorem permutation_local_lemma {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (dom : I → Finset V) (val : I → Equiv.Perm V) (N : I → Finset I)
    (hcons : ∀ i j, i ≠ j → j ∉ N i → Consistent (dom i) (val i) (dom j) (val j))
    (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hprod : ∀ i, (Fintype.card {p : Equiv.Perm V // Agrees (dom i) (val i) p} : ℝ) /
      Fintype.card (Equiv.Perm V) ≤ x i * ∏ j ∈ N i, (1 - x j)) :
    ∃ p : Equiv.Perm V, ∀ i, ¬ Agrees (dom i) (val i) p := by
  classical
  let Ω := Equiv.Perm V
  let M : ℝ := Fintype.card Ω
  have hM : 0 < M := by
    change (0 : ℝ) < (Fintype.card (Equiv.Perm V) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm V))
  have cardEq (A : Type _) (F G : Fintype A) : @Fintype.card A F = @Fintype.card A G :=
    congrArg (@Fintype.card A) (Subsingleton.elim F G)
  let w : Ω → ℝ := fun _ => 1 / M
  let bad (i : I) (p : Ω) := Agrees (dom i) (val i) p
  let clear (S : Finset I) (p : Ω) := ∀ j ∈ S, ¬ bad j p
  have hclear (S : Finset I) : avoidanceMass w bad S =
      (Fintype.card {p : Ω // clear S p} : ℝ) / M := by
    trans (∑ p : Ω, @ite ℝ (clear S p) (Classical.propDecidable _) (1/Fintype.card Ω) 0)
    · apply Finset.sum_congr rfl
      intro p _
      by_cases hc : ∀ j ∈ S, ¬bad j p <;> simp [w,M,clear,hc]
    · refine (uniform_event_mass (Ω := Ω) (clear S)).trans ?_
      exact congrArg (fun k : ℕ => (k : ℝ) / M) (cardEq _ _ _)
  have hjoint (i : I) (S : Finset I) : jointAvoidanceMass w bad i S =
      (Fintype.card {p : Ω // bad i p ∧ clear S p} : ℝ) / M := by
    trans (∑ p : Ω, @ite ℝ (bad i p ∧ clear S p) (Classical.propDecidable _) (1/Fintype.card Ω) 0)
    · apply Finset.sum_congr rfl
      intro p _
      by_cases hc : bad i p ∧ ∀ j ∈ S, ¬bad j p <;> simp only [w,M,clear,if_pos,if_neg,hc]
    · refine (uniform_event_mass (Ω := Ω) (fun p => bad i p ∧ clear S p)).trans ?_
      exact congrArg (fun k : ℕ => (k : ℝ) / M) (cardEq _ _ _)
  have horig (i : I) : jointAvoidanceMass w bad i ∅ =
      (Fintype.card {p : Ω // bad i p} : ℝ) / M := by
    simpa [clear] using hjoint i ∅
  have hn (i : I) (S : Finset I) (hi : i ∉ S) (hdis : Disjoint S (N i)) :
      jointAvoidanceMass w bad i S ≤ jointAvoidanceMass w bad i ∅ * avoidanceMass w bad S := by
    have h := canonical_negative_dependency (dom i) (val i)
      (fun j : {j // j ∈ S} => dom j.val) (fun j => val j.val)
      (fun j => hcons i j.val (fun he => hi (he ▸ j.property))
        (fun hj => (Finset.disjoint_left.mp hdis) j.property hj))
    have hnat : Fintype.card {p : Ω // bad i p ∧ clear S p} * Fintype.card Ω ≤
        Fintype.card {p : Ω // bad i p} * Fintype.card {p : Ω // clear S p} := by
      simpa only [bad,clear,Subtype.forall] using h
    have hreal : (Fintype.card {p : Ω // bad i p ∧ clear S p} : ℝ) * M ≤
        (Fintype.card {p : Ω // bad i p} : ℝ) * (Fintype.card {p : Ω // clear S p} : ℝ) := by
      dsimp [M]
      exact_mod_cast hnat
    rw [hjoint, horig, hclear, div_mul_div_comm]
    apply (div_le_div_iff₀ hM (mul_pos hM hM)).2
    nlinarith only [mul_le_mul_of_nonneg_right hreal hM.le]
  have hnorm : ∑ p, w p = 1 := by
    change (∑ _ : Ω, (1 : ℝ) / M) = 1
    simp [M, div_eq_mul_inv, ne_of_gt hM]
  obtain ⟨_,hpos⟩ := finite_lopsided_local_lemma w bad N x
    (fun _ => (one_div_pos.mpr hM).le) hnorm hn hx0 hx1
    (fun i => (horig i).le.trans (hprod i))
  rw [hclear] at hpos
  have hab : 0 < (Fintype.card {p : Ω // clear Finset.univ p} : ℝ) :=
    (div_pos_iff_of_pos_right hM).mp hpos
  obtain ⟨⟨p,hp⟩⟩ := Fintype.card_pos_iff.mp (by exact_mod_cast hab :
    0 < Fintype.card {p : Ω // clear Finset.univ p})
  exact ⟨p,fun i => hp i (Finset.mem_univ _)⟩

end
end DenseVTSpanning
