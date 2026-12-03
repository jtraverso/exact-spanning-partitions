module

public import Mathlib

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V]

/-- A successor permutation with the arc entering the origin omitted. Its
other arcs are all edges of the given physical relation. -/
def PrefactorValid (R : V → V → Prop) (x : V) (p : Equiv.Perm V) : Prop :=
  ∀ y, y ≠ x → R (p.symm y) y

/-- Exchange the two heads. The omitted arc now starts at the old predecessor
of w, while the old terminus points to w. -/
def prefactorSwitch (x w : V) (p : Equiv.Perm V) : Equiv.Perm V :=
  p.trans (Equiv.swap x w)

theorem prefactorSwitch_head (x w : V) (p : Equiv.Perm V) :
    (prefactorSwitch x w p).symm x = p.symm w := by
  change p.symm ((Equiv.swap x w).symm x) = p.symm w
  simp

theorem prefactorSwitch_target (x w : V) (p : Equiv.Perm V) :
    (prefactorSwitch x w p).symm w = p.symm x := by
  change p.symm ((Equiv.swap x w).symm w) = p.symm x
  simp

theorem prefactorSwitch_other {x w y : V} (p : Equiv.Perm V) (hy : y ≠ x) (hw : y ≠ w) :
    (prefactorSwitch x w p).symm y = p.symm y := by
  change p.symm ((Equiv.swap x w).symm y) = p.symm y
  simp [Equiv.swap_apply_of_ne_of_ne hy hw]

theorem prefactorSwitch_valid {R : V → V → Prop} {x w : V} {p : Equiv.Perm V}
    (h : PrefactorValid R x p) (hedge : R (p.symm x) w) :
    PrefactorValid R x (prefactorSwitch x w p) := by
  intro y hy
  by_cases hw : y = w
  · subst y
    rwa [prefactorSwitch_target]
  · rw [prefactorSwitch_other p hy hw]
    exact h y hy

/-- The missing arc is the only test needed to close the open factor. -/
theorem closePrefactor {R : V → V → Prop} {x : V} {p : Equiv.Perm V}
    (h : PrefactorValid R x p) (hclose : R (p.symm x) x) : ∀ v, R v (p v) := by
  intro v
  by_cases hv : p v = x
  · have hc := hclose
    rw [← hv, p.symm_apply_apply] at hc
    exact hc
  · simpa only [p.symm_apply_apply] using h (p v) hv

/-- An extension tests both the new edge and an arbitrary state-dependent
rule excluding disallowed termini or protected parts of the prefactor. -/
inductive PrefactorSteps (R : V → V → Prop) (allow : Equiv.Perm V → V → Prop)
    (x : V) (base : Equiv.Perm V) : ℕ → Equiv.Perm V → Prop where
  | zero : PrefactorSteps R allow x base 0 base
  | step {j p w} : PrefactorSteps R allow x base j p → w ≠ x → R (p.symm x) w →
      allow p w → PrefactorSteps R allow x base (j+1) (prefactorSwitch x w p)

theorem prefactorSteps_valid {R : V → V → Prop} {allow : Equiv.Perm V → V → Prop}
    {x : V} {base p : Equiv.Perm V} {j : ℕ} (h : PrefactorSteps R allow x base j p)
    (hbase : PrefactorValid R x base) : PrefactorValid R x p := by
  induction h with
  | zero => exact hbase
  | step prev hw hedge ha ih => exact prefactorSwitch_valid ih hedge

variable [Fintype V]

/-- Heads other than the common origin whose current incoming edge differs
from that of the original permutation. -/
def prefactorChanged (x : V) (base p : Equiv.Perm V) : Finset V :=
  Finset.univ.filter (fun y => y ≠ x ∧ p.symm y ≠ base.symm y)

theorem prefactorSwitch_changed_subset (x w : V) (base p : Equiv.Perm V) :
    prefactorChanged x base (prefactorSwitch x w p) ⊆ insert w (prefactorChanged x base p) := by
  intro y hy
  obtain ⟨hyx, hne⟩ := (Finset.mem_filter.mp hy).2
  by_cases hyw : y = w
  · exact Finset.mem_insert.mpr (Or.inl hyw)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hyx, by rwa [prefactorSwitch_other p hyx hyw] at hne⟩))

theorem prefactorSteps_changed_le {R : V → V → Prop} {allow : Equiv.Perm V → V → Prop}
    {x : V} {base p : Equiv.Perm V} {j : ℕ} (h : PrefactorSteps R allow x base j p) :
    (prefactorChanged x base p).card ≤ j := by
  induction h with
  | zero => simp [prefactorChanged]
  | @step j p w prev hw hedge ha ih =>
    exact (Finset.card_le_card (prefactorSwitch_changed_subset x w base p)).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1))

end
end DenseVTSpanning
