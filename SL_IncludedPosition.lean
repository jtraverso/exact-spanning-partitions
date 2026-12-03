module

public import SL_ConditionalPermutation

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every unordered sample test, inclusion splits into one equal-sized
class per possible position of the included value. -/
theorem block_inclusion_pin_count (s : Finset V) (a v : V) (ha : a ∈ s)
    (B : Finset V → Prop) :
    Fintype.card {p : Equiv.Perm V // B (s.image p) ∧ v ∈ s.image p} =
      s.card * Fintype.card {p : Equiv.Perm V // p a = v ∧ B (s.image p)} := by
  classical
  let P := Finset.univ.filter (fun p : Equiv.Perm V => B (s.image p) ∧ v ∈ s.image p)
  have maps : (P : Set (Equiv.Perm V)).MapsTo (fun p => p.symm v) s := by
    intro p hp
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).2.2
    change p.symm v ∈ s
    rw [← he, p.symm_apply_apply]
    exact hx
  have fiber (b : V) (hb : b ∈ s) :
      (P.filter (fun p => p.symm v = b)).card =
        Fintype.card {p : Equiv.Perm V // p a = v ∧ B (s.image p)} := by
    let swap := Equiv.swap a b
    have himage : s.image swap = s := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        by_cases hya : y = a
        · simpa only [hya, swap, Equiv.swap_apply_left] using hb
        by_cases hyb : y = b
        · simpa only [hyb, swap, Equiv.swap_apply_right] using ha
        simpa only [swap, Equiv.swap_apply_of_ne_of_ne hya hyb] using hy
      · exact (Finset.card_image_of_injective _ swap.injective).symm.le
    let shift : Equiv.Perm (Equiv.Perm V) :=
      ⟨fun p => swap.trans p, fun p => swap.trans p,
        fun p => by ext x; change p (swap (swap x)) = p x; rw [Equiv.swap_apply_self],
        fun p => by ext x; change p (swap (swap x)) = p x; rw [Equiv.swap_apply_self]⟩
    have sample (p : Equiv.Perm V) : s.image (shift p) = s.image p := by
      change s.image (p ∘ swap) = s.image p
      rw [← Finset.image_image, himage]
    have coord (p : Equiv.Perm V) : (shift p).symm v = b ↔ p a = v := by
      have hat : shift p b = p a := by change p (Equiv.swap a b b) = p a; rw [Equiv.swap_apply_right]
      constructor
      · intro he
        rw [← hat, ← he, (shift p).apply_symm_apply]
      · intro he
        apply (shift p).injective
        rw [(shift p).apply_symm_apply, hat, he]
    let ev : {p : Equiv.Perm V // p a = v ∧ B (s.image p)} ≃
        ↥(P.filter (fun p => p.symm v = b)) :=
      shift.subtypeEquiv (fun p => by
        change (p a = v ∧ B (s.image p)) ↔ shift p ∈ P.filter (fun q => q.symm v = b)
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, sample, coord]
        exact ⟨fun h => ⟨⟨h.2, Finset.mem_image.mpr ⟨a,ha,h.1⟩⟩,h.1⟩,
          fun h => ⟨h.2,h.1.1⟩⟩)
    simpa only [Fintype.card_coe] using (Fintype.card_congr ev).symm
  calc
    _ = P.card := Fintype.card_subtype _
    _ = ∑ b ∈ s, (P.filter (fun p => p.symm v = b)).card := Finset.card_eq_sum_card_fiberwise maps
    _ = ∑ _ ∈ s, Fintype.card {p : Equiv.Perm V // p a = v ∧ B (s.image p)} :=
      Finset.sum_congr rfl fiber
    _ = _ := by simp

private theorem card_eq_of_explicit_equiv {X Y : Type*} {i : Fintype X} {j : Fintype Y}
    (e : X ≃ Y) : @Fintype.card X i = @Fintype.card Y j :=
  @Fintype.card_congr X Y i j e

/-- Conditioning on a value appearing in a block is identical, for unordered
sample tests, to fixing it at any specified position in that block. -/
theorem block_inclusion_pin_mass (s : Finset V) (a v : V) (ha : a ∈ s)
    (B : Finset V → Prop) :
    (Fintype.card {p : Equiv.Perm V // B (s.image p) ∧ v ∈ s.image p} : ℝ) /
      Fintype.card {p : Equiv.Perm V // v ∈ s.image p} =
    (Fintype.card {p : Equiv.Perm V // p a = v ∧ B (s.image p)} : ℝ) /
      Fintype.card {p : Equiv.Perm V // p a = v} := by
  have hden : Fintype.card {p : Equiv.Perm V // v ∈ s.image p} =
      s.card * Fintype.card {p : Equiv.Perm V // p a = v} := by
    refine Eq.trans ?_ ((block_inclusion_pin_count s a v ha (fun _ => True)).trans ?_)
    · apply card_eq_of_explicit_equiv
      exact (Equiv.refl (Equiv.Perm V)).subtypeEquiv (fun _ => by simp)
    · apply congrArg (fun k : ℕ => s.card * k)
      apply card_eq_of_explicit_equiv
      exact (Equiv.refl (Equiv.Perm V)).subtypeEquiv (fun _ => by simp)
  rw [block_inclusion_pin_count s a v ha B, hden, Nat.cast_mul, Nat.cast_mul]
  have hs : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨a,ha⟩).ne'
  exact mul_div_mul_left _ _ hs

/-- The same conditional law expressed directly on the free permutation. -/
theorem block_inclusion_free_mass (s : Finset V) (a v : V) (ha : a ∈ s)
    (t : Equiv.Perm V) (ht : t a = v) (B : Finset V → Prop) :
    (Fintype.card {p : Equiv.Perm V // B (s.image p) ∧ v ∈ s.image p} : ℝ) /
      Fintype.card {p : Equiv.Perm V // v ∈ s.image p} =
    (Fintype.card {r : Equiv.Perm (FreePosition {a}) //
      B (s.image (((conditionalPermutation {a} t).symm r).val))} : ℝ) /
      Fintype.card (Equiv.Perm (FreePosition {a})) := by
  refine (block_inclusion_pin_mass s a v ha B).trans (Eq.trans ?_
    (conditionalPermutation_event_mass {a} t (fun p => B (s.image p))))
  have hagr (p : Equiv.Perm V) : Agrees {a} t p ↔ p a = v := by simp [Agrees, ht]
  apply congrArg₂ (fun x y : ℕ => (x : ℝ) / (y : ℝ))
  · exact card_eq_of_explicit_equiv ((Equiv.refl (Equiv.Perm V)).subtypeEquiv
      (fun p => (hagr p).symm.and Iff.rfl))
  · exact card_eq_of_explicit_equiv ((Equiv.refl (Equiv.Perm V)).subtypeEquiv
      (fun p => (hagr p).symm))

end
end DenseVTSpanning.PermutationSampling
