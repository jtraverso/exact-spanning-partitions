module

public import SL_PrefactorSwitch

@[expose] public section
namespace DenseVTSpanning

open Equiv.Perm
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The first k vertices after the origin (including it), and the last k
vertices up to the open terminus. Repetitions on short cycles are harmless. -/
def prefactorEnds (x : V) (p : Equiv.Perm V) (k : ℕ) : Finset V :=
  (Finset.range k).image (fun i : ℕ => (p ^ i) x) ∪
    (Finset.range k).image (fun i : ℕ => (p⁻¹ ^ (i+1)) x)

theorem prefactorEnds_card (x : V) (p : Equiv.Perm V) (k : ℕ) :
    (prefactorEnds x p k).card ≤ 2*k := by
  unfold prefactorEnds
  refine (Finset.card_union_le _ _).trans ?_
  have h₁ := Finset.card_image_le (s := Finset.range k) (f := fun i : ℕ => (p ^ i) x)
  have h₂ := Finset.card_image_le (s := Finset.range k) (f := fun i : ℕ => (p⁻¹ ^ (i+1)) x)
  simp only [Finset.card_range] at h₁ h₂
  omega

def guardedPrefactor (x : V) (k : ℕ) (p : Equiv.Perm V) (w : V) : Prop :=
  p.symm w ∉ prefactorEnds x p k

private theorem pow_in (p : Equiv.Perm V) (C : Finset V)
    (h : p.IsCycleOn (C : Set V)) {z : V} (hz : z ∈ C) :
    ∀ i : ℕ, (p ^ i) z ∈ C := by
  intro i
  induction i with
  | zero => simpa using hz
  | succ i ih =>
    rw [pow_succ', mul_apply]
    exact h.1.mapsTo ih

private theorem cycleOn_congr {p q : Equiv.Perm V} {C : Finset V}
    (h : p.IsCycleOn (C : Set V)) (heq : ∀ y ∈ C, p y = q y) : q.IsCycleOn (C : Set V) := by
  refine ⟨h.1.congr heq, ?_⟩
  intro a ha b hb
  obtain ⟨i, _, hi⟩ := h.exists_pow_eq ha hb
  have cmp (n : ℕ) : (p^n) a = (q^n) a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' q, mul_apply, mul_apply,
        heq _ (pow_in p C h ha n), ih]
  exact ⟨(i : ℤ), by rw [zpow_natCast, ← cmp i, hi]⟩

/-- After a guarded switch each short cycle disjoint from the origin has
exactly its old physical predecessor map and is a cycle of the old factor. -/
theorem guardedSwitch_inherits_short_cycle (x w : V) (p : Equiv.Perm V) (C : Finset V)
    (k : ℕ) (hguard : guardedPrefactor x k p w) (hC : C.card < k)
    (hx : x ∉ C) (hq : (prefactorSwitch x w p).IsCycleOn (C : Set V)) :
    p.IsCycleOn (C : Set V) ∧ ∀ y ∈ C, (prefactorSwitch x w p).symm y = p.symm y := by
  let q := prefactorSwitch x w p
  have hqi : q⁻¹.IsCycleOn (C : Set V) := hq.inv
  have hw : w ∉ C := by
    intro hw
    have hlen : 0 < C.card := Finset.card_pos.mpr ⟨w,hw⟩
    have trace : ∀ i : ℕ, 0 < i → i ≤ C.card → (q⁻¹ ^ i) w = (p⁻¹ ^ i) x := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        intro hi hiC
        by_cases zi : i = 0
        · subst i
          simp only [Nat.zero_add, pow_one, Equiv.Perm.coe_inv, q]
          change (prefactorSwitch x w p).symm w = p.symm x
          exact prefactorSwitch_target x w p
        · have hlt : i < C.card := by omega
          have hiw : (q⁻¹ ^ i) w ≠ w := by
            intro h
            have hd := (hqi.pow_apply_eq hw).mp h
            exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd (by omega) hd)
          have hix : (q⁻¹ ^ i) w ≠ x := fun he => hx (he ▸ pow_in q⁻¹ C hqi hw i)
          rw [pow_succ', pow_succ' p⁻¹, mul_apply, mul_apply]
          exact (prefactorSwitch_other p hix hiw).trans (congrArg p.symm (ih (by omega) hlt.le))
    have hret : (p⁻¹ ^ C.card) x = w := (trace _ hlen le_rfl).symm.trans (hqi.pow_card_apply hw)
    apply hguard
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨C.card, Finset.mem_range.mpr hC, by
      rw [pow_succ', mul_apply, hret]; rfl⟩
  have heq (y : V) (hy : y ∈ C) : q.symm y = p.symm y :=
    prefactorSwitch_other p (fun he => hx (he ▸ hy)) (fun he => hw (he ▸ hy))
  exact ⟨(cycleOn_congr (p := q⁻¹) (q := p⁻¹) hqi heq).of_inv, heq⟩

theorem guardedSteps_inherit_short_cycle {R : V → V → Prop} {x : V} {k j : ℕ}
    {base p : Equiv.Perm V} (hs : PrefactorSteps R (guardedPrefactor x k) x base j p)
    {C : Finset V} (hC : C.card < k) (hx : x ∉ C) (hp : p.IsCycleOn (C : Set V)) :
    base.IsCycleOn (C : Set V) := by
  induction hs with
  | zero => exact hp
  | @step j p w h hw he hg ih =>
    exact ih (guardedSwitch_inherits_short_cycle x w p C k hg hC hx hp).1

/-- Every extension preserves the initial (shortest) cycle's ordered prefix
up to its last vertex. Closing outside this prefix makes a strictly longer cycle. -/
theorem guardedSteps_preserve_prefix {R : V → V → Prop} {x : V} {k j : ℕ}
    {base p : Equiv.Perm V} (hs : PrefactorSteps R (guardedPrefactor x k) x base j p)
    {C : Finset V} (hx : x ∈ C) (hc : base.IsCycleOn (C : Set V)) (hk : C.card ≤ k) :
    ∀ i < C.card, (p^i) x = (base^i) x := by
  induction hs with
  | zero => intros; rfl
  | @step j p w h hw he hg ih =>
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ i inner =>
      intro hi
      have hi' : i < C.card := by omega
      have hb : (base^(i+1)) x ≠ x := by
        intro hfix
        have hd := (hc.pow_apply_eq hx).mp hfix
        exact (Nat.not_le_of_lt hi) (Nat.le_of_dvd (by omega) hd)
      have hw' : p ((base ^ i) x) ≠ w := by
        intro heq
        apply hg
        apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
        rw [ih i hi', ← heq, p.symm_apply_apply]
      have hx' : p ((base ^ i) x) ≠ x := by
        rw [← ih i hi', ← mul_apply, ← pow_succ']
        simpa only [ih (i+1) hi] using hb
      rw [pow_succ', mul_apply, inner hi']
      change Equiv.swap x w (p ((base ^ i) x)) = _
      rw [Equiv.swap_apply_of_ne_of_ne hx' hw', ← ih i hi', ← mul_apply, ← pow_succ']
      exact ih (i+1) hi

/-- The finite family counts actual vertex sets of cycles of order s. -/
def factorCyclesOfOrder (p : Equiv.Perm V) (s : ℕ) : Finset (Finset V) :=
  Finset.univ.filter (fun C => C.card = s ∧ p.IsCycleOn (C : Set V))

/-- Closing at a terminus outside the initial cycle strictly decreases
the number of cycles of its order, and preserves every strictly smaller order
obstruction at the level of actual cycle sets. -/
theorem guardedSteps_improve_cycles {R : V → V → Prop} {x : V} {j k : ℕ}
    {base p : Equiv.Perm V} (hs : PrefactorSteps R (guardedPrefactor x k) x base j p)
    {C : Finset V} (hx : x ∈ C) (hc : base.IsCycleOn (C : Set V))
    (hk : C.card < k) (hout : p.symm x ∉ C) :
    (factorCyclesOfOrder p C.card).card < (factorCyclesOfOrder base C.card).card ∧
    ∀ D : Finset V, D.card ≤ C.card → p.IsCycleOn (D : Set V) →
      x ∉ D ∧ base.IsCycleOn (D : Set V) := by
  have hpre := guardedSteps_preserve_prefix hs hx hc hk.le
  have small (D : Finset V) (hD : D.card ≤ C.card) (hcy : p.IsCycleOn (D : Set V)) :
      x ∉ D ∧ base.IsCycleOn (D : Set V) := by
    have nox : x ∉ D := by
      intro hxd
      have hn : 0 < D.card := Finset.card_pos.mpr ⟨x,hxd⟩
      have he : (p ^ (D.card-1)) x = p.symm x := by
        apply p.injective
        rw [p.apply_symm_apply, ← mul_apply, ← pow_succ', Nat.sub_add_cancel hn]
        exact hcy.pow_card_apply hxd
      apply hout
      rw [← he, hpre _ (by omega)]
      exact pow_in base C hc hx _
    exact ⟨nox, guardedSteps_inherit_short_cycle hs (lt_of_le_of_lt hD hk) nox hcy⟩
  refine ⟨?_, small⟩
  have hsub : factorCyclesOfOrder p C.card ⊆ factorCyclesOfOrder base C.card := by
    intro D hD
    obtain ⟨hd,hp⟩ := (Finset.mem_filter.mp hD).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, (small D hd.le hp).2⟩
  apply Finset.card_lt_card (lt_of_le_of_ne hsub ?_)
  intro eq
  have hCmem : C ∈ factorCyclesOfOrder base C.card :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hc⟩
  rw [← eq] at hCmem
  exact (small C le_rfl (Finset.mem_filter.mp hCmem).2.2).1 hx

end
end DenseVTSpanning
