module

public import SL_PinnedSampling

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Average away additional exposed coordinates, without a factor for the
number of possible values or any independence assumption. -/
theorem pinnedMass_coarsen (D R : Finset V) (t : Equiv.Perm V)
    (B : Equiv.Perm V → Prop) (c : ℝ)
    (h : ∀ u, Agrees D t u → pinnedMass (D ∪ R) u B ≤ c) :
    pinnedMass D t B ≤ c := by
  classical
  let H := Finset.univ.filter (fun p : Equiv.Perm V => Agrees D t p)
  let J := H.filter B
  let key (p : Equiv.Perm V) (x : ↥R) := p x.val
  let I := H.image key
  have Hmap : (H : Set (Equiv.Perm V)).MapsTo key I :=
    fun p hp => Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have Jmap : (J : Set (Equiv.Perm V)).MapsTo key I :=
    fun p hp => Hmap (Finset.mem_filter.mp hp).1
  have fiber (i) (hi : i ∈ I) :
      ((J.filter (fun p => key p = i)).card : ℝ) ≤
        c * ((H.filter (fun p => key p = i)).card : ℝ) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    have hut : Agrees D t u := (Finset.mem_filter.mp hu).2
    have he (p : Equiv.Perm V) :
        Agrees (D ∪ R) u p ↔ Agrees D t p ∧ key p = key u := by
      constructor
      · intro hp
        exact ⟨fun x hx => (hp x (Finset.mem_union_left _ hx)).trans (hut x hx),
          funext (fun x => hp x.val (Finset.mem_union_right _ x.property))⟩
      · rintro ⟨hp,hk⟩ x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (hp x hx).trans (hut x hx).symm
        · exact congrFun hk ⟨x,hx⟩
    have ef : H.filter (fun p => key p = key u) =
        Finset.univ.filter (fun p => Agrees (D ∪ R) u p) := by
      ext p
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, he]
    have ej : J.filter (fun p => key p = key u) =
        Finset.univ.filter (fun p => Agrees (D ∪ R) u p ∧ B p) := by
      ext p
      simp only [J,H,Finset.mem_filter,Finset.mem_univ,true_and,he]
      tauto
    have hpos : 0 < Fintype.card {p : Equiv.Perm V // Agrees (D ∪ R) u p} :=
      Fintype.card_pos_iff.mpr ⟨⟨u,fun _ _ => rfl⟩⟩
    have hv := (div_le_iff₀ (Nat.cast_pos.mpr hpos : (0:ℝ)<_)).mp (h u hut)
    rw [ef,ej]
    simpa only [Fintype.card_subtype] using hv
  have hsum := Finset.sum_le_sum (s := I) fiber
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise Jmap, ← Finset.card_eq_sum_card_fiberwise Hmap] at hsum
  have hpos : 0 < Fintype.card {p : Equiv.Perm V // Agrees D t p} :=
    Fintype.card_pos_iff.mpr ⟨⟨t,fun _ _ => rfl⟩⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr hpos : (0:ℝ)<_)).mpr
  have hj : J = Finset.univ.filter (fun p => Agrees D t p ∧ B p) := by
    ext p
    simp [J,H]
  rw [hj] at hsum
  simpa only [Fintype.card_subtype,H] using hsum

/-- Finite union bound in one fixed permutation stratum. -/
theorem pinnedMass_union {I : Type*} [Fintype I] (D : Finset V)
    (t : Equiv.Perm V) (E : I → Equiv.Perm V → Prop) :
    pinnedMass D t (fun p => ∃ i, E i p) ≤ ∑ i, pinnedMass D t (E i) := by
  classical
  let F (i : I) := Finset.univ.filter (fun p : Equiv.Perm V => Agrees D t p ∧ E i p)
  have he : Finset.univ.filter (fun p : Equiv.Perm V => Agrees D t p ∧ ∃ i, E i p) =
      Finset.univ.biUnion F := by
    ext p
    simp only [F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hD,i,hi⟩ => ⟨i,hD,hi⟩, fun ⟨i,hD,hi⟩ => ⟨hD,i,hi⟩⟩
  have h := Finset.card_biUnion_le (s := (Finset.univ : Finset I)) (t := F)
  unfold pinnedMass
  simp only [Fintype.card_subtype]
  rw [he, ← Finset.sum_div, ← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast h

end
end DenseVTSpanning.PermutationSampling
