module

public import Mathlib

@[expose] public section

namespace DenseVTSpanning
namespace PermutationSampling

open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A canonical event specifies the values of a permutation on a fixed set. -/
def Agrees (s : Finset V) (t p : Equiv.Perm V) : Prop := ∀ x ∈ s, p x = t x

/-- Compatibility excludes disagreement on a position and collisions of values
from two distinct positions. -/
def Consistent (s : Finset V) (t : Equiv.Perm V) (u : Finset V) (r : Equiv.Perm V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ u, (a = b ↔ t a = r b)

def pin (p t : Equiv.Perm V) (a : V) : Equiv.Perm V :=
  p.trans (Equiv.swap (p a) (t a))

private theorem pin_at (p t : Equiv.Perm V) (a : V) : pin p t a a = t a :=
  Equiv.swap_apply_left _ _

/-- Forcing a coordinate preserves every already realised compatible event. -/
theorem pin_preserves {s u : Finset V} {t r p : Equiv.Perm V} {a : V}
    (ha : a ∈ s) (hc : Consistent s t u r) (hp : Agrees u r p) :
    Agrees u r (pin p t a) := by
  intro b hb
  by_cases hab : a = b
  · subst b
    exact (pin_at p t a).trans ((hc a ha a hb).1 rfl)
  · have hpne : p b ≠ p a := fun he => hab (p.injective he.symm)
    have htne : p b ≠ t a := by
      rw [hp b hb]
      exact fun he => hab ((hc a ha b hb).2 he.symm)
    exact (Equiv.swap_apply_of_ne_of_ne hpne htne).trans (hp b hb)

private abbrev Stratum (s : Finset V) (t : Equiv.Perm V) := {p : Equiv.Perm V // Agrees s t p}

private def pinEquiv (s : Finset V) (t : Equiv.Perm V) (a : V) (ha : a ∉ s) :
    Stratum s t ≃ {x : V // x ∉ s} × Stratum (insert a s) t where
  toFun p :=
    (⟨t.symm (p.val a), by
       intro hx
       have h := p.property (t.symm (p.val a)) hx
       rw [t.apply_symm_apply] at h
       exact ha ((p.val.injective h) ▸ hx)⟩,
     ⟨pin p.val t a, by
       intro x hx
       rcases Finset.mem_insert.mp hx with h | hx
       · simpa [h] using pin_at p.val t a
       · have hxa : x ≠ a := fun he => ha (he ▸ hx)
         have h₁ : p.val x ≠ p.val a := fun he => hxa (p.val.injective he)
         have h₂ : p.val x ≠ t a := by
           rw [p.property x hx]
           exact fun he => hxa (t.injective he)
         exact (Equiv.swap_apply_of_ne_of_ne h₁ h₂).trans (p.property x hx)⟩)
  invFun z :=
    ⟨z.2.val.trans (Equiv.swap (t z.1.val) (t a)), by
      intro x hx
      have h := z.2.property x (Finset.mem_insert_of_mem hx)
      change Equiv.swap _ _ (z.2.val x) = t x
      rw [h]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro he
        exact z.1.property ((t.injective he) ▸ hx)
      · intro he
        exact ha ((t.injective he) ▸ hx)⟩
  left_inv p := by
    apply Subtype.ext
    ext x
    change Equiv.swap (t (t.symm (p.val a))) (t a)
      (Equiv.swap (p.val a) (t a) (p.val x)) = p.val x
    rw [t.apply_symm_apply, Equiv.swap_apply_self]
  right_inv z := by
    obtain ⟨⟨b,hb⟩,⟨q,hq⟩⟩ := z
    have hqa := hq a (Finset.mem_insert_self a s)
    have hm : Equiv.swap (t b) (t a) (q a) = t b := by
      rw [hqa, Equiv.swap_apply_right]
    apply Prod.ext
    · apply Subtype.ext
      change t.symm (Equiv.swap (t b) (t a) (q a)) = b
      rw [hm, t.symm_apply_apply]
    · apply Subtype.ext
      ext x
      change Equiv.swap (Equiv.swap (t b) (t a) (q a)) (t a)
        (Equiv.swap (t b) (t a) (q x)) = q x
      rw [hm, Equiv.swap_apply_self]

private def allCount (s : Finset V) (t : Equiv.Perm V) : ℕ := Fintype.card (Stratum s t)

private def avoidCount (s : Finset V) (t : Equiv.Perm V) (A : Equiv.Perm V → Prop) : ℕ :=
  Fintype.card {p : Stratum s t // A p.val}

private theorem count_insert (s : Finset V) (t : Equiv.Perm V) (a : V) (ha : a ∉ s)
    (A B : Equiv.Perm V → Prop) (hA : ∀ p, A (pin p t a) → B p) :
    Fintype.card {x : V // x ∉ s} * avoidCount (insert a s) t A ≤ avoidCount s t B ∧
    Fintype.card {x : V // x ∉ s} * allCount (insert a s) t = allCount s t := by
  let e := pinEquiv s t a ha
  constructor
  · let f (z : {x : V // x ∉ s} × {p : Stratum (insert a s) t // A p.val}) :
        {p : Stratum s t // B p.val} :=
      ⟨e.symm (z.1,z.2.val), hA _ (by
        have h := congrArg (fun y : {x : V // x ∉ s} × Stratum (insert a s) t => y.2.val)
          (e.apply_symm_apply (z.1,z.2.val))
        change pin (e.symm (z.1,z.2.val)).val t a = z.2.val.val at h
        rw [h]
        exact z.2.property)⟩
    have hf : Function.Injective f := by
      intro z w he
      have ht := congrArg Subtype.val he
      change e.symm (z.1,z.2.val) = e.symm (w.1,w.2.val) at ht
      have hh := e.symm.injective ht
      have h₁ := congrArg (fun y : {x : V // x ∉ s} × Stratum (insert a s) t => y.1) hh
      have h₂ := congrArg (fun y : {x : V // x ∉ s} × Stratum (insert a s) t => y.2) hh
      exact Prod.ext h₁ (Subtype.ext h₂)
    simpa [avoidCount] using Fintype.card_le_of_injective f hf
  · simpa [allCount] using (Fintype.card_congr e).symm

/-- Under uniform permutations, conditioning on any number of compatible
canonical assignments can only decrease the chance of avoiding all the
specified nonconflicting events. The inequality uses exact integer counts. -/
theorem canonical_negative_dependency (s : Finset V) (t : Equiv.Perm V)
    {I : Type*} (domain : I → Finset V) (value : I → Equiv.Perm V)
    (hcompat : ∀ i, Consistent s t (domain i) (value i)) :
    let A := fun p : Equiv.Perm V => ∀ i, ¬ Agrees (domain i) (value i) p
    Fintype.card {p : Equiv.Perm V // Agrees s t p ∧ A p} * Fintype.card (Equiv.Perm V) ≤
      Fintype.card {p : Equiv.Perm V // Agrees s t p} * Fintype.card {p : Equiv.Perm V // A p} := by
  classical
  let A := fun p : Equiv.Perm V => ∀ i, ¬ Agrees (domain i) (value i) p
  let emptyAll : Stratum (∅ : Finset V) t ≃ Equiv.Perm V :=
    ⟨Subtype.val, fun p => ⟨p, by simp [Agrees]⟩, fun _ => rfl, fun _ => rfl⟩
  let emptyAvoid : {p : Stratum (∅ : Finset V) t // A p.val} ≃ {p : Equiv.Perm V // A p} :=
    ⟨fun p => ⟨p.val.val,p.property⟩, fun p => ⟨emptyAll.symm p.val,p.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let both : {p : Stratum s t // A p.val} ≃ {p : Equiv.Perm V // Agrees s t p ∧ A p} :=
    ⟨fun p => ⟨p.val.val,p.val.property,p.property⟩,
      fun p => ⟨⟨p.val,p.property.1⟩,p.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hind (r : Finset V) (hr : r ⊆ s) :
      avoidCount r t A * allCount ∅ t ≤ allCount r t * avoidCount ∅ t A := by
    induction r using Finset.induction_on with
    | empty => exact le_of_eq (Nat.mul_comm _ _)
    | @insert a r ha ih =>
      have ha' := hr (Finset.mem_insert_self a r)
      have hr' : r ⊆ s := fun x hx => hr (Finset.mem_insert_of_mem hx)
      have hforce (p : Equiv.Perm V) (hp : A (pin p t a)) : A p :=
        fun i he => hp i (pin_preserves ha' (hcompat i) he)
      obtain ⟨hbound,heq⟩ := count_insert r t a ha A A hforce
      let k := Fintype.card {x : V // x ∉ r}
      have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨a,ha⟩⟩
      have hcalc : k * (avoidCount (insert a r) t A * allCount ∅ t) ≤
          k * (allCount (insert a r) t * avoidCount ∅ t A) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, heq]
        exact (Nat.mul_le_mul_right _ hbound).trans (ih hr')
      exact Nat.le_of_mul_le_mul_left hcalc hk
  have hfinal := hind s (fun _ h => h)
  change Fintype.card {p : Equiv.Perm V // Agrees s t p ∧ A p} * _ ≤ _ * _
  rw [← Fintype.card_congr both, ← Fintype.card_congr emptyAll, ← Fintype.card_congr emptyAvoid]
  exact hfinal

private theorem card_for_pin_instances {X : Type*} {i j : Fintype X} :
    @Fintype.card X i = @Fintype.card X j := @Fintype.card_congr X X i j (Equiv.refl X)

/-- Conditioning on a partial assignment costs at most one relaxation per
prescribed coordinate, whenever applying a pin has this effect on the test.
The comparison is an exact finite counting inequality. -/
theorem conditioned_event_relaxation (s : Finset V) (t : Equiv.Perm V)
    (A : ℕ → Equiv.Perm V → Prop)
    (hstep : ∀ k a p, A k (pin p t a) → A (k+1) p) :
    Fintype.card {p : Equiv.Perm V // Agrees s t p ∧ A 0 p} * Fintype.card (Equiv.Perm V) ≤
      Fintype.card {p : Equiv.Perm V // Agrees s t p} *
        Fintype.card {p : Equiv.Perm V // A s.card p} := by
  classical
  let emptyAll : Stratum (∅ : Finset V) t ≃ Equiv.Perm V :=
    ⟨Subtype.val, fun p => ⟨p, by simp [Agrees]⟩, fun _ => rfl, fun _ => rfl⟩
  let emptyAvoid : {p : Stratum (∅ : Finset V) t // A s.card p.val} ≃
      {p : Equiv.Perm V // A s.card p} :=
    ⟨fun p => ⟨p.val.val,p.property⟩, fun p => ⟨emptyAll.symm p.val,p.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let both : {p : Stratum s t // A 0 p.val} ≃
      {p : Equiv.Perm V // Agrees s t p ∧ A 0 p} :=
    ⟨fun p => ⟨p.val.val,p.val.property,p.property⟩,
      fun p => ⟨⟨p.val,p.property.1⟩,p.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hind (r : Finset V) (k : ℕ) :
      avoidCount r t (A k) * allCount ∅ t ≤
        allCount r t * avoidCount ∅ t (A (r.card+k)) := by
    induction r using Finset.induction_on generalizing k with
    | empty => simp [Nat.mul_comm]
    | @insert a r ha ih =>
      obtain ⟨hbound, heq⟩ := count_insert r t a ha (A k) (A (k+1)) (hstep k a)
      let m := Fintype.card {x : V // x ∉ r}
      have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨a,ha⟩⟩
      have h : m * (avoidCount (insert a r) t (A k) * allCount ∅ t) ≤
          m * (allCount (insert a r) t * avoidCount ∅ t (A (r.card+(k+1)))) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, heq]
        exact (Nat.mul_le_mul_right _ hbound).trans (ih (k+1))
      have hidx : r.card+(k+1) = (insert a r).card+k := by
        rw [Finset.card_insert_of_notMem ha]
        omega
      rw [hidx] at h
      exact Nat.le_of_mul_le_mul_left h hm
  rw [← Fintype.card_congr both, ← Fintype.card_congr emptyAll,
    ← Fintype.card_congr emptyAvoid]
  first
  | exact hind s 0
  | convert hind s 0 using 1 <;> unfold avoidCount allCount <;> congr 1 <;> exact card_for_pin_instances

/-- One forced assignment changes a sum of bounded weights on any sample by
at most one, even if both exchanged values occur in the sample. -/
theorem sample_sum_pin_dist (S : Finset V) (w : V → ℝ) (hw0 : ∀ v, 0 ≤ w v)
    (hw1 : ∀ v, w v ≤ 1) (p t : Equiv.Perm V) (a : V) :
    |(∑ x ∈ S, w (pin p t a x)) - ∑ x ∈ S, w (p x)| ≤ 1 := by
  classical
  have upper (f : V → ℝ) (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ 1) :
      (∑ x ∈ S, f (pin p t a x)) ≤ (∑ x ∈ S, f (p x)) + 1 := by
    let b := p.symm (t a)
    have pb : p b = t a := p.apply_symm_apply _
    have swap_b : pin p t a b = p a := by
      change Equiv.swap (p a) (t a) (p b) = p a
      rw [pb, Equiv.swap_apply_right]
    have unchanged (x : V) (ha : x ≠ a) (hb : x ≠ b) : pin p t a x = p x :=
      Equiv.swap_apply_of_ne_of_ne (fun h => ha (p.injective h))
        (fun h => hb (p.injective (h.trans pb.symm)))
    have point : ∃ z : V, ∀ x : V, f (pin p t a x) ≤ f (p x) + (if x = z then 1 else 0) := by
      by_cases hc : f (p a) ≤ f (t a)
      · refine ⟨a, fun x => ?_⟩
        by_cases ha : x = a
        · subst x
          simp only [eq_self, ite_true]
          linarith only [h1 (pin p t a a), h0 (p a)]
        · rw [if_neg ha, add_zero]
          by_cases hb : x = b
          · subst x
            rwa [swap_b, pb]
          · exact le_of_eq (congrArg f (unchanged x ha hb))
      · refine ⟨b, fun x => ?_⟩
        by_cases hb : x = b
        · subst x
          simp only [eq_self, ite_true]
          linarith only [h1 (pin p t a b), h0 (p b)]
        · rw [if_neg hb, add_zero]
          by_cases ha : x = a
          · subst x
            rw [pin_at]
            exact le_of_not_ge hc
          · exact le_of_eq (congrArg f (unchanged x ha hb))
    obtain ⟨z,hz⟩ := point
    have h := Finset.sum_le_sum (s := S) (fun x _ => hz x)
    rw [Finset.sum_add_distrib] at h
    have hi : (∑ x ∈ S, (if x = z then (1 : ℝ) else 0)) ≤ 1 := by
      by_cases hm : z ∈ S <;> simp [hm]
    linarith only [h,hi]
  have hu := upper w hw0 hw1
  have hl := upper (fun v => 1-w v) (fun v => sub_nonneg.mpr (hw1 v))
    (fun v => by linarith only [hw0 v])
  simp only [Finset.sum_sub_distrib] at hl
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

end
end PermutationSampling
end DenseVTSpanning

