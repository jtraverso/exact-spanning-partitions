module

public import SL_F03Statements
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! Physical blow-ups of odd cycles, on the finite ordinals of the challenge. -/

public section

namespace DenseVTSpanning

private theorem bool_two_steps {a b d : Bool} (h : a ≠ b) (h' : b ≠ d) : d = a := by
  cases a <;> cases b <;> cases d <;> simp_all

open scoped Classical

/-- The blow-up of the q-cycle by independent sets of size s. The size of the
host is q*s, even when the two distinguished endpoints share a colour fibre. -/
theorem existsCycleBlowupWithDegree (q s : ℕ) (hq : 5 ≤ q) (ho : q % 2 = 1) (hs : 2 ≤ s) :
    ∃ (G : SimpleGraph (V (q*s))) (fibre : V (q*s) → ZMod q) (u v : V (q*s)),
      Host (2 / (q : ℝ)) G ∧ (¬ ∃ c : V (q*s) → Bool, Colouring G c) ∧
      (∀ x, G.degree x = 2*s) ∧ u ≠ v ∧ fibre u = fibre v ∧
      (∀ x y, G.Adj x y → fibre y = fibre x + 1 ∨ fibre y = fibre x - 1) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  let e : V (q*s) ≃ ZMod q × Fin s :=
    Fintype.equivOfCardEq (by simp [V,ZMod.card])
  let fibre : V (q*s) → ZMod q := fun x => (e x).1
  let atV (z : ZMod q) (i : Fin s) : V (q*s) := e.symm (z,i)
  have fAt (z : ZMod q) (i : Fin s) : fibre (atV z i) = z := by simp [fibre,atV]
  have hone : (1 : ZMod q) ≠ 0 := by
    intro hz
    have := ZMod.one_eq_zero_iff.mp hz
    omega
  have dirs (z : ZMod q) : z + 1 ≠ z - 1 := by
    intro h
    have hh : (1 : ZMod q) = -1 := add_left_cancel
      (show z + 1 = z + -1 from by simpa only [sub_eq_add_neg] using h)
    rcases ZMod.neg_one_eq_one_iff.mp hh.symm with hq' | hq' <;> omega
  let G : SimpleGraph (V (q*s)) := {
    Adj := fun x y => fibre y = fibre x + 1 ∨ fibre y = fibre x - 1
    symm := ⟨by
      intro x y h
      rcases h with h|h
      · right; rw [h] <;> abel
      · left; rw [h] <;> abel⟩
    loopless := ⟨by
      intro x h
      rcases h with h|h
      · apply hone
        exact add_left_cancel
          (show fibre x + 1 = fibre x + 0 from h.symm.trans (add_zero _).symm)
      · have hz : (-1 : ZMod q) = 0 := add_left_cancel
          (show fibre x + -1 = fibre x + 0 from by
            rw [← sub_eq_add_neg, ← h, add_zero])
        exact hone (neg_eq_zero.mp hz)⟩ }
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  have forward (z : ZMod q) (i j : Fin s) : G.Adj (atV z i) (atV (z+1) j) := by
    apply Or.inl
    rw [fAt,fAt]
  have conn : G.Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).2
    refine ⟨atV 0 i0,?_⟩
    have reach (t : ℕ) : ∀ j : Fin s,
        G.Reachable (atV 0 i0) (atV ((t+1 : ℕ) : ZMod q) j) := by
      induction t with
      | zero =>
        intro j
        simpa using (forward 0 i0 j).reachable
      | succ t ih =>
        intro j
        simpa only [Nat.cast_succ] using
          (ih i0).trans (forward ((t+1 : ℕ) : ZMod q) i0 j).reachable
    intro x
    let t := (fibre x - 1).val
    have eqf : ((t+1 : ℕ) : ZMod q) = fibre x := by
      simp [t,ZMod.natCast_zmod_val]
    have eqx : atV (fibre x) (e x).2 = x := by simp [atV,fibre]
    simpa only [eqf,eqx] using reach t (e x).2
  have transitive : ∀ x y, ∃ a : Equiv.Perm (V (q*s)), IsAut G a ∧ a x = y := by
    intro x y
    let d := fibre y - fibre x
    let move : Equiv.Perm (ZMod q) := {
      toFun := fun z => z + d
      invFun := fun z => z - d
      left_inv := by intro z; change z + d - d = z; simp
      right_inv := by intro z; change z - d + d = z; simp }
    let swap := Equiv.swap (e x).2 (e y).2
    let a : Equiv.Perm (V (q*s)) := (e.trans (move.prodCongr swap)).trans e.symm
    have fa (w : V (q*s)) : fibre (a w) = fibre w + d := by
      change (e (e.symm _)).1 = _
      rw [Equiv.apply_symm_apply]
      rfl
    refine ⟨a,?_,?_⟩
    · intro u v
      change (fibre (a v) = fibre (a u)+1 ∨ fibre (a v) = fibre (a u)-1) ↔
        (fibre v = fibre u+1 ∨ fibre v = fibre u-1)
      rw [fa,fa]
      rw [show fibre u + d + 1 = (fibre u + 1) + d by abel,
          show fibre u + d - 1 = (fibre u - 1) + d by abel]
      simp
    · apply e.injective
      change e (e.symm _) = e y
      rw [Equiv.apply_symm_apply]
      apply Prod.ext
      · change fibre x + (fibre y - fibre x) = fibre y
        abel
      · exact Equiv.swap_apply_left _ _
  have degree (x : V (q*s)) : G.degree x = 2*s := by
    let vertex (b : Bool) (i : Fin s) := atV (if b then fibre x + 1 else fibre x - 1) i
    have isNeighbor (b : Bool) (i : Fin s) : G.Adj x (vertex b i) := by
      cases b
      · exact Or.inr (fAt _ _)
      · exact Or.inl (fAt _ _)
    let w : Bool × Fin s → G.neighborSet x := fun p => ⟨vertex p.1 p.2, isNeighbor _ _⟩
    have inj : Function.Injective w := by
      rintro ⟨b,i⟩ ⟨c,j⟩ h
      have hpair := congrArg (fun t : G.neighborSet x => e t.val) h
      change e (e.symm _) = e (e.symm _) at hpair
      simp only [Equiv.apply_symm_apply] at hpair
      have hi : i = j := congrArg Prod.snd hpair
      have hf := congrArg Prod.fst hpair
      cases b <;> cases c
      · exact Prod.ext rfl hi
      · exact False.elim ((dirs (fibre x)) hf.symm)
      · exact False.elim ((dirs (fibre x)) hf)
      · exact Prod.ext rfl hi
    have surj : Function.Surjective w := by
      intro y
      have adj : fibre y.val = fibre x + 1 ∨ fibre y.val = fibre x - 1 := y.property
      rcases adj with pos | neg
      · refine ⟨(true, (e y.val).2), ?_⟩
        apply Subtype.ext
        apply e.injective
        change e (e.symm (fibre x + 1, (e y.val).2)) = e y.val
        rw [Equiv.apply_symm_apply]
        exact Prod.ext pos.symm rfl
      · refine ⟨(false, (e y.val).2), ?_⟩
        apply Subtype.ext
        apply e.injective
        change e (e.symm (fibre x - 1, (e y.val).2)) = e y.val
        rw [Equiv.apply_symm_apply]
        exact Prod.ext neg.symm rfl
    calc
      G.degree x = Fintype.card (G.neighborSet x) := (G.card_neighborSet_eq_degree x).symm
      _ = Fintype.card (Bool × Fin s) := (Fintype.card_congr (Equiv.ofBijective w ⟨inj,surj⟩)).symm
      _ = 2*s := by simp
  have host : Host (2 / (q : ℝ)) G := by
    refine ⟨conn,transitive,?_⟩
    intro x
    have hqReal : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have count : (2 / (q : ℝ)) * ((q*s : ℕ) : ℝ) = ((2*s : ℕ) : ℝ) := by
      push_cast
      field_simp [hqReal] <;> ring
    rw [count]
    have dcast : ((2*s : ℕ) : ℝ) ≤ (G.degree x : ℝ) := by
      exact_mod_cast (Nat.le_of_eq (degree x).symm)
    have degree_eq (i j : Fintype (G.neighborSet x)) :
        ((@SimpleGraph.degree _ G x i : ℕ) : ℝ) =
          ((@SimpleGraph.degree _ G x j : ℕ) : ℝ) := by
      rw [Subsingleton.elim i j]
    exact dcast.trans (le_of_eq (degree_eq _ _))
  have noColour : ¬ ∃ c : V (q*s) → Bool, Colouring G c := by
    rintro ⟨colour,proper⟩
    let seq (i : ℕ) := colour (atV (i : ZMod q) i0)
    have adjacent (i : ℕ) : seq i ≠ seq (i+1) := by
      change colour (atV _ _) ≠ colour (atV _ _)
      simpa only [Nat.cast_add,Nat.cast_one] using proper _ _ (forward (i : ZMod q) i0 i0)
    have evenColour (i : ℕ) : seq (2*i) = seq 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [show 2 * (i + 1) = 2*i+2 by omega]
        exact (bool_two_steps (adjacent (2*i)) (adjacent (2*i+1))).trans ih
    have hq' : 2*(q/2)+1 = q := by omega
    have hz : seq q = seq 0 := by simp [seq,ZMod.natCast_self]
    exact adjacent (2*(q/2)) ((evenColour _).trans (by rw [hq',hz]))
  refine ⟨G,fibre,atV 0 i0,atV 0 i1,host,noColour,?_,?_,?_,?_⟩
  · intro x
    have instance_independent (i j : Fintype (G.neighborSet x)) :
        @SimpleGraph.degree _ G x i = @SimpleGraph.degree _ G x j := by
      rw [Subsingleton.elim i j]
    exact (instance_independent _ _).trans (degree x)
  · intro h
    have hh := congrArg (fun t => (e t).2.val) h
    simpa [atV,i0,i1] using hh
  · rw [fAt,fAt]
  · intro x y h
    exact h

/-- The blow-up of the q-cycle by independent sets of size s. The size of the
host is q*s, even when the two distinguished endpoints share a colour fibre. -/
theorem existsCycleBlowup (q s : ℕ) (hq : 5 ≤ q) (ho : q % 2 = 1) (hs : 2 ≤ s) :
    ∃ (G : SimpleGraph (V (q*s))) (fibre : V (q*s) → ZMod q) (u v : V (q*s)),
      Host (2 / (q : ℝ)) G ∧ (¬ ∃ c : V (q*s) → Bool, Colouring G c) ∧
      u ≠ v ∧ fibre u = fibre v ∧
      (∀ x y, G.Adj x y → fibre y = fibre x + 1 ∨ fibre y = fibre x - 1) := by
  obtain ⟨G, f, u, v, h, nc, _, uv, same, step⟩ := existsCycleBlowupWithDegree q s hq ho hs
  exact ⟨G, f, u, v, h, nc, uv, same, step⟩

end DenseVTSpanning
