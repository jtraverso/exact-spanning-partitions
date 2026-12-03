module

public import SL_BlockAssignments

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped Classical BigOperators
noncomputable section

abbrev SizedBlockSubset (V : Type*) (k : ℕ) := {T : Finset V // T.card = k}

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem translate_equal_size (s t : Finset V) (h : s.card = t.card) :
    ∃ g : Equiv.Perm V, s.image g = t := by
  let i := Finset.equivOfCardEq h
  let j : ((s : Set V)ᶜ : Set V) ≃ ((t : Set V)ᶜ : Set V) :=
    Fintype.equivOfCardEq (by
      change Fintype.card {x : V // x ∉ s} = Fintype.card {x : V // x ∉ t}
      simp [h])
  let lift := (Equiv.Set.compl (s := (s : Set V)) (t := (t : Set V)) i).symm j
  refine ⟨lift.val, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have he := lift.property ⟨x,hx⟩
    rw [he]
    exact (i ⟨x,hx⟩).property
  · intro hy
    let x := i.symm ⟨y,hy⟩
    refine Finset.mem_image.mpr ⟨x.val, x.property, (lift.property x).trans ?_⟩
    exact congrArg Subtype.val (i.apply_symm_apply ⟨y,hy⟩)

private def blockSubset (s : Finset V) (p : Equiv.Perm V) : SizedBlockSubset V s.card :=
  ⟨s.image p, Finset.card_image_of_injective _ p.injective⟩

private def blockMultiplicity (s : Finset V) :=
  Fintype.card {p : Equiv.Perm V // blockSubset s p = ⟨s,rfl⟩}

private theorem multiplicity_pos (s : Finset V) : 0 < blockMultiplicity s := by
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨Equiv.refl V, Subtype.ext ?_⟩⟩
  change s.image id = s
  simp

private theorem block_fiber_card (s : Finset V) (t : SizedBlockSubset V s.card) :
    Fintype.card {p : Equiv.Perm V // blockSubset s p = t} = blockMultiplicity s := by
  obtain ⟨g,hg⟩ := translate_equal_size s t.val t.property.symm
  let shift : Equiv.Perm (Equiv.Perm V) :=
    ⟨fun p => p.trans g, fun p => p.trans g.symm,
      fun p => by ext x; exact g.symm_apply_apply _,
      fun p => by ext x; exact g.apply_symm_apply _⟩
  have hiff (p : Equiv.Perm V) :
      blockSubset s p = ⟨s,rfl⟩ ↔ blockSubset s (shift p) = t := by
    simp only [Subtype.ext_iff]
    change s.image p = s ↔ s.image (g ∘ p) = t.val
    rw [← Finset.image_image, ← hg]
    exact (Finset.image_inj g.injective).symm
  exact (Fintype.card_congr (shift.subtypeEquiv hiff)).symm

private theorem block_predicate_count (s : Finset V) (B : Finset V → Prop) :
    Fintype.card {p : Equiv.Perm V // B (s.image p)} =
      Fintype.card {t : SizedBlockSubset V s.card // B t.val} * blockMultiplicity s := by
  classical
  let P := Finset.univ.filter (fun p : Equiv.Perm V => B (s.image p))
  let A := Finset.univ.filter (fun t : SizedBlockSubset V s.card => B t.val)
  have hmap : (P : Set (Equiv.Perm V)).MapsTo (blockSubset s) A := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  rw [Fintype.card_subtype, Fintype.card_subtype]
  change P.card = A.card * blockMultiplicity s
  calc
    _ = ∑ t ∈ A, (P.filter (fun p => blockSubset s p = t)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ _ ∈ A, blockMultiplicity s := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← block_fiber_card s t, Fintype.card_subtype]
      apply congrArg Finset.card
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro heq
        have htB : B t.val := (Finset.mem_filter.mp ht).2
        have himage : s.image p = t.val := congrArg Subtype.val heq
        exact ⟨himage.symm ▸ htB, heq⟩
    _ = _ := by simp

private theorem block_uniform_ratio (s : Finset V) (B D : Finset V → Prop) :
    (Fintype.card {p : Equiv.Perm V // B (s.image p)} : ℝ) /
      Fintype.card {p : Equiv.Perm V // D (s.image p)} =
    (Fintype.card {t : SizedBlockSubset V s.card // B t.val} : ℝ) /
      Fintype.card {t : SizedBlockSubset V s.card // D t.val} := by
  rw [block_predicate_count s B, block_predicate_count s D, Nat.cast_mul, Nat.cast_mul]
  have hc : (blockMultiplicity s : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos s).ne'
  exact mul_div_mul_right _ _ hc

/-- The image of a fixed block under a uniform permutation is a uniform
subset of the prescribed cardinality. -/
theorem block_uniform_subset_mass (s : Finset V) (B : Finset V → Prop) :
    (Fintype.card {p : Equiv.Perm V // B (s.image p)} : ℝ) / Fintype.card (Equiv.Perm V) =
    (Fintype.card {t : SizedBlockSubset V s.card // B t.val} : ℝ) /
      Fintype.card (SizedBlockSubset V s.card) := by
  simpa using block_uniform_ratio s B (fun _ => True)

private theorem card_eq_for_instances {X : Type*} {i j : Fintype X} :
    @Fintype.card X i = @Fintype.card X j :=
  congrArg (fun k : Fintype X => @Fintype.card X k) (Subsingleton.elim i j)

/-- The permutation image and uniform subset models agree after conditioning
on a fixed value being included. The count ratios also agree at size zero. -/
theorem block_uniform_containing_mass (s : Finset V) (B : Finset V → Prop) (v : V) :
    (Fintype.card {p : Equiv.Perm V // B (s.image p) ∧ v ∈ s.image p} : ℝ) /
      Fintype.card {p : Equiv.Perm V // v ∈ s.image p} =
    (Fintype.card {t : SizedBlockSubset V s.card // B t.val ∧ v ∈ t.val} : ℝ) /
      Fintype.card {t : SizedBlockSubset V s.card // v ∈ t.val} := by
  refine Eq.trans ?_ ((block_uniform_ratio s (fun T => B T ∧ v ∈ T)
    (fun T => v ∈ T)).trans ?_)
  all_goals
    apply congrArg₂ (fun x y : ℕ => (x : ℝ) / (y : ℝ)) <;> exact card_eq_for_instances

end
end DenseVTSpanning.PermutationSampling
