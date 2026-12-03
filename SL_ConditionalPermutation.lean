module

public import SL_Permutation

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev FreePosition (D : Finset V) := {x : V // x ∉ D}

/-- Remove the fixed values by composing on the value side with the inverse
of the prescribed permutation. The resulting permutation fixes D pointwise. -/
def normalizeAgreement (D : Finset V) (t : Equiv.Perm V) :
    {p : Equiv.Perm V // Agrees D t p} ≃
      {p : Equiv.Perm V // ∀ x : (D : Set V), p x.val = x.val} where
  toFun p := ⟨p.val.trans t.symm, fun x => by
    change t.symm (p.val x.val) = x.val
    rw [p.property x.val x.property, t.symm_apply_apply]⟩
  invFun r := ⟨r.val.trans t, fun x hx => by
    change t (r.val x) = t x
    rw [r.property ⟨x,hx⟩]⟩
  left_inv p := by
    apply Subtype.ext
    ext x
    exact t.apply_symm_apply _
  right_inv r := by
    apply Subtype.ext
    ext x
    exact t.symm_apply_apply _

/-- The uniform finite stratum obtained by prescribing a partial assignment
is in bijection with all permutations of the unprescribed positions. -/
def conditionalPermutation (D : Finset V) (t : Equiv.Perm V) :
    {p : Equiv.Perm V // Agrees D t p} ≃ Equiv.Perm (FreePosition D) :=
  (normalizeAgreement D t).trans (Equiv.Set.compl (s := (D : Set V)) (t := (D : Set V))
    (Equiv.refl (D : Set V)))

theorem conditionalPermutation_apply (D : Finset V) (t : Equiv.Perm V)
    (p : {p : Equiv.Perm V // Agrees D t p}) (x : FreePosition D) :
    ((conditionalPermutation D t p) x).val = t.symm (p.val x.val) := rfl

theorem conditionalPermutation_symm_free (D : Finset V) (t : Equiv.Perm V)
    (r : Equiv.Perm (FreePosition D)) (x : FreePosition D) :
    ((conditionalPermutation D t).symm r).val x.val = t (r x).val := by
  have he := conditionalPermutation_apply D t ((conditionalPermutation D t).symm r) x
  rw [(conditionalPermutation D t).apply_symm_apply] at he
  rw [he, t.apply_symm_apply]

theorem conditionalPermutation_symm_fixed (D : Finset V) (t : Equiv.Perm V)
    (r : Equiv.Perm (FreePosition D)) (x : V) (hx : x ∈ D) :
    ((conditionalPermutation D t).symm r).val x = t x :=
  ((conditionalPermutation D t).symm r).property x hx

/-- A test on full permutations, jointly with the forced assignment, has
the same count as that test on reconstructed free permutations. -/
theorem conditionalPermutation_event_count (D : Finset V) (t : Equiv.Perm V)
    (B : Equiv.Perm V → Prop) :
    Fintype.card {p : Equiv.Perm V // Agrees D t p ∧ B p} =
    Fintype.card {r : Equiv.Perm (FreePosition D) // B (((conditionalPermutation D t).symm r).val)} := by
  let e := conditionalPermutation D t
  let split : {p : Equiv.Perm V // Agrees D t p ∧ B p} ≃
      {p : {p : Equiv.Perm V // Agrees D t p} // B p.val} :=
    ⟨fun p => ⟨⟨p.val,p.property.1⟩,p.property.2⟩,
      fun p => ⟨p.val.val,p.val.property,p.property⟩, fun _ => rfl, fun _ => rfl⟩
  let transfer : {p : {p : Equiv.Perm V // Agrees D t p} // B p.val} ≃
      {r : Equiv.Perm (FreePosition D) // B (e.symm r).val} :=
    e.subtypeEquiv (fun p => by rw [e.symm_apply_apply])
  exact Fintype.card_congr (split.trans transfer)

/-- Conditioning on agreement leaves the complementary permutation uniform. -/
theorem conditionalPermutation_event_mass (D : Finset V) (t : Equiv.Perm V)
    (B : Equiv.Perm V → Prop) :
    (Fintype.card {p : Equiv.Perm V // Agrees D t p ∧ B p} : ℝ) /
      Fintype.card {p : Equiv.Perm V // Agrees D t p} =
    (Fintype.card {r : Equiv.Perm (FreePosition D) // B (((conditionalPermutation D t).symm r).val)} : ℝ) /
      Fintype.card (Equiv.Perm (FreePosition D)) := by
  rw [conditionalPermutation_event_count, Fintype.card_congr (conditionalPermutation D t)]

end
end DenseVTSpanning.PermutationSampling
