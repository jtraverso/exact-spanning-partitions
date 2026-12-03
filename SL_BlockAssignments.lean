module

public import SL_Permutation

@[expose] public section

namespace DenseVTSpanning.PermutationSampling

open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distinct restrictions of full permutations to the positions of a block. -/
abbrev BlockAssignment (s : Finset V) :=
  {f : (↑s → V) // ∃ p : Equiv.Perm V, (fun x : ↑s => p x.val) = f}

def blockRestriction (s : Finset V) (p : Equiv.Perm V) : BlockAssignment s :=
  ⟨fun x => p x.val, p, rfl⟩

def blockRepresentative {s : Finset V} (a : BlockAssignment s) : Equiv.Perm V :=
  Classical.choose a.property

def blockValues {s : Finset V} (a : BlockAssignment s) : Finset V :=
  Finset.univ.image a.val

theorem agrees_blockRepresentative_iff {s : Finset V} (a : BlockAssignment s)
    (p : Equiv.Perm V) : Agrees s (blockRepresentative a) p ↔ blockRestriction s p = a := by
  have hrep (x : ↑s) : blockRepresentative a x.val = a.val x :=
    congrFun (Classical.choose_spec a.property) x
  constructor
  · intro h
    apply Subtype.ext
    funext x
    exact (h x.val x.property).trans (hrep x)
  · intro h x hx
    have he := congrFun (congrArg Subtype.val h) (⟨x,hx⟩ : ↑s)
    exact he.trans (hrep ⟨x,hx⟩).symm

theorem blockValues_restriction (s : Finset V) (p : Equiv.Perm V) :
    blockValues (blockRestriction s p) = s.image p := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨x.val, x.property, hx⟩
  · intro hv
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨⟨x,hx⟩, Finset.mem_univ _, he⟩

theorem image_blockRepresentative {s : Finset V} (a : BlockAssignment s) :
    s.image (blockRepresentative a) = blockValues a := by
  have he := (agrees_blockRepresentative_iff a (blockRepresentative a)).1 (fun _ _ => rfl)
  rw [← blockValues_restriction, he]

theorem distinct_block_events_disjoint {s : Finset V} {a b : BlockAssignment s}
    (hab : a ≠ b) : Disjoint {p : Equiv.Perm V | Agrees s (blockRepresentative a) p}
      {p : Equiv.Perm V | Agrees s (blockRepresentative b) p} := by
  apply Set.disjoint_left.mpr
  intro p ha hb
  exact hab (((agrees_blockRepresentative_iff a p).1 ha).symm.trans
    ((agrees_blockRepresentative_iff b p).1 hb))

/-- The canonical events for exactly the bad assignments partition all
permutations whose unordered block sample is bad. -/
theorem block_bad_count (s : Finset V) (B : Finset V → Prop) :
    (∑ a ∈ Finset.univ.filter (fun a : BlockAssignment s => B (blockValues a)),
      Fintype.card {p : Equiv.Perm V // Agrees s (blockRepresentative a) p}) =
      Fintype.card {p : Equiv.Perm V // B (s.image p)} := by
  classical
  let P := Finset.univ.filter (fun p : Equiv.Perm V => B (s.image p))
  let A := Finset.univ.filter (fun a : BlockAssignment s => B (blockValues a))
  have maps : (P : Set (Equiv.Perm V)).MapsTo (blockRestriction s) A := by
    intro p hp
    have hgood : B (s.image p) := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [blockValues_restriction]⟩
  calc
    _ = ∑ a ∈ A, (P.filter (fun p => blockRestriction s p = a)).card := by
      apply Finset.sum_congr rfl
      intro a haA
      rw [Fintype.card_subtype]
      congr 1
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
        agrees_blockRepresentative_iff]
      constructor
      · intro h
        refine ⟨?_, h⟩
        have ha : B (blockValues a) := (Finset.mem_filter.mp haA).2
        rwa [← h, blockValues_restriction] at ha
      · exact And.right
    _ = P.card := (Finset.card_eq_sum_card_fiberwise maps).symm
    _ = _ := (Fintype.card_subtype _).symm

/-- Restricting the sum to assignments using a given value counts the joint
event that the unordered sample is bad and contains that value. -/
theorem block_bad_value_count (s : Finset V) (B : Finset V → Prop) (v : V) :
    (∑ a ∈ (Finset.univ.filter (fun a : BlockAssignment s => B (blockValues a))).filter
      (fun a => v ∈ blockValues a),
      Fintype.card {p : Equiv.Perm V // Agrees s (blockRepresentative a) p}) =
      Fintype.card {p : Equiv.Perm V // B (s.image p) ∧ v ∈ s.image p} := by
  refine Eq.trans ?_ ((block_bad_count s (fun S => B S ∧ v ∈ S)).trans ?_)
  · apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · apply congrArg (fun inst : Fintype {p : Equiv.Perm V // B (s.image p) ∧ v ∈ s.image p} =>
        @Fintype.card _ inst)
    exact Subsingleton.elim _ _

/-- Uniform canonical probabilities add to the bad-sample probability. -/
theorem block_bad_mass (s : Finset V) (B : Finset V → Prop) :
    (∑ a ∈ Finset.univ.filter (fun a : BlockAssignment s => B (blockValues a)),
      (Fintype.card {p : Equiv.Perm V // Agrees s (blockRepresentative a) p} : ℝ) /
        Fintype.card (Equiv.Perm V)) =
      (Fintype.card {p : Equiv.Perm V // B (s.image p)} : ℝ) / Fintype.card (Equiv.Perm V) := by
  rw [← Finset.sum_div]
  congr 1
  exact_mod_cast block_bad_count s B

theorem block_bad_value_mass (s : Finset V) (B : Finset V → Prop) (v : V) :
    (∑ a ∈ (Finset.univ.filter (fun a : BlockAssignment s => B (blockValues a))).filter
      (fun a => v ∈ blockValues a),
      (Fintype.card {p : Equiv.Perm V // Agrees s (blockRepresentative a) p} : ℝ) /
        Fintype.card (Equiv.Perm V)) =
      (Fintype.card {p : Equiv.Perm V // B (s.image p) ∧ v ∈ s.image p} : ℝ) /
        Fintype.card (Equiv.Perm V) := by
  rw [← Finset.sum_div]
  congr 1
  exact_mod_cast block_bad_value_count s B v

/-- The exact inclusion marginal for a block of positions, by permutation
symmetry followed by summation over all population values. -/
theorem block_value_marginal_count (s : Finset V) (v : V) :
    Fintype.card V * Fintype.card {p : Equiv.Perm V // v ∈ s.image p} =
      s.card * Fintype.card (Equiv.Perm V) := by
  classical
  let c := ∑ p : Equiv.Perm V, if v ∈ s.image p then (1 : ℕ) else 0
  have hc : Fintype.card {p : Equiv.Perm V // v ∈ s.image p} = c := by
    rw [Fintype.card_subtype]
    change _ = ∑ p : Equiv.Perm V, if v ∈ s.image p then (1 : ℕ) else 0
    rw [← Finset.sum_filter]
    simp
  have same (w : V) : (∑ p : Equiv.Perm V, if w ∈ s.image p then (1 : ℕ) else 0) = c := by
    let t := Equiv.swap v w
    let shift : Equiv.Perm (Equiv.Perm V) :=
      ⟨fun p => p.trans t, fun p => p.trans t.symm,
        fun p => by ext x; exact t.symm_apply_apply _,
        fun p => by ext x; exact t.apply_symm_apply _⟩
    rw [← Equiv.sum_comp shift (fun p : Equiv.Perm V => if w ∈ s.image p then (1 : ℕ) else 0)]
    apply Finset.sum_congr rfl
    intro p _
    have hiff : w ∈ s.image (shift p) ↔ v ∈ s.image p := by
      constructor
      · intro h
        obtain ⟨x,hx,hy⟩ := Finset.mem_image.mp h
        refine Finset.mem_image.mpr ⟨x,hx,t.injective ?_⟩
        exact hy.trans (Equiv.swap_apply_left v w).symm
      · intro h
        obtain ⟨x,hx,hy⟩ := Finset.mem_image.mp h
        refine Finset.mem_image.mpr ⟨x,hx,?_⟩
        change t (p x) = w
        rw [hy]
        exact Equiv.swap_apply_left v w
    simp only [hiff]
  have each (p : Equiv.Perm V) :
      (∑ w : V, if w ∈ s.image p then (1 : ℕ) else 0) = s.card := by
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (fun w => w ∈ s.image p) = s.image p := by ext; simp
    rw [heq]
    simp [Finset.card_image_of_injective _ p.injective]
  calc
    _ = ∑ w : V, ∑ p : Equiv.Perm V, if w ∈ s.image p then (1 : ℕ) else 0 := by
      simp only [same, hc, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
    _ = ∑ p : Equiv.Perm V, ∑ w : V, if w ∈ s.image p then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp only [each, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]

theorem block_value_marginal (s : Finset V) (v : V) :
    (Fintype.card {p : Equiv.Perm V // v ∈ s.image p} : ℝ) / Fintype.card (Equiv.Perm V) =
      (s.card : ℝ) / Fintype.card V := by
  letI : Nonempty V := ⟨v⟩
  have hv : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm V) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm V))
  apply (div_eq_div_iff hp.ne' hv.ne').2
  have h := block_value_marginal_count s v
  rw [Nat.mul_comm (Fintype.card V)] at h
  exact_mod_cast h

end
end DenseVTSpanning.PermutationSampling

