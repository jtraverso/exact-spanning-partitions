module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! Odd closed walks in cyclic fibres. This uses the actual ±1 adjacency of
consecutive fibres. The modulus need not be odd for the obstruction. -/

public section

namespace DenseVTSpanning

/-- The integer displacement of a cyclic unit walk has absolute value bounded
by its length and the same parity as its length, even when a step wraps around. -/
theorem liftUnitWalk {q : ℕ} (v : ℕ → ZMod q) (k : ℕ) :
    (∀ i, i < k → v (i + 1) = v i + 1 ∨ v (i + 1) = v i - 1) →
    ∃ z : ℤ, v k = v 0 + (z : ZMod q) ∧
      -(k : ℤ) ≤ z ∧ z ≤ (k : ℤ) ∧ z % 2 = (k : ℤ) % 2 := by
  induction k with
  | zero =>
    intro _
    exact ⟨0, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro step
    obtain ⟨z,hz,hlo,hhi,hpar⟩ := ih (fun i hi => step i (by omega))
    rcases step k (Nat.lt_succ_self _) with h | h
    · refine ⟨z+1,?_,?_,?_,?_⟩
      · calc
          v (k+1) = v k + 1 := h
          _ = v 0 + ((z+1 : ℤ) : ZMod q) := by rw [hz]; push_cast <;> abel
      · push_cast <;> omega
      · push_cast <;> omega
      · push_cast <;> omega
    · refine ⟨z-1,?_,?_,?_,?_⟩
      · calc
          v (k+1) = v k - 1 := h
          _ = v 0 + ((z-1 : ℤ) : ZMod q) := by rw [hz]; push_cast <;> abel
      · push_cast <;> omega
      · push_cast <;> omega
      · push_cast <;> omega

/-- An odd closed walk of cyclic unit steps has at least the modulus many steps. -/
theorem modulus_le_closed_odd_unit_walk {q k : ℕ} (v : ℕ → ZMod q)
    (step : ∀ i, i < k → v (i + 1) = v i + 1 ∨ v (i + 1) = v i - 1)
    (closed : v k = v 0) (oddLength : k % 2 = 1) : q ≤ k := by
  by_contra hshort
  obtain ⟨z,hz,hlo,hhi,hpar⟩ := liftUnitWalk v k step
  have hzmod : (z : ZMod q) = 0 := by
    have heq : v 0 + (z : ZMod q) = v 0 + 0 := calc
      v 0 + (z : ZMod q) = v k := hz.symm
      _ = v 0 := closed
      _ = v 0 + 0 := (add_zero _).symm
    exact add_left_cancel heq
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).1 hzmod
  have hz0 : z = 0 := by
    by_cases hsign : 0 ≤ z
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hsign (by omega : z < (q : ℤ)) hdvd
    · have hneg : (q : ℤ) ∣ -z := by simpa using hdvd
      have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt
        (by omega : 0 ≤ -z) (by omega : -z < (q : ℤ)) hneg
      omega
  omega

/-- Transfer directly from a physical sequence of vertices. The endpoints
may be different host vertices. Equality is needed only for their fibre labels. -/
theorem modulus_le_odd_projected_path {V : Type*} {q k : ℕ}
    (E : V → V → Prop) (fibre : V → ZMod q)
    (projectEdge : ∀ u v, E u v →
      fibre v = fibre u + 1 ∨ fibre v = fibre u - 1)
    (W : Fin (k + 1) → V)
    (steps : ∀ i j : Fin (k + 1), i.val + 1 = j.val → E (W i) (W j))
    (closed : fibre (W (Fin.last k)) = fibre (W 0))
    (oddLength : k % 2 = 1) : q ≤ k := by
  let v : ℕ → ZMod q := fun i => if hi : i ≤ k then fibre (W ⟨i, by omega⟩) else 0
  have live (i : ℕ) (hi : i ≤ k) : v i = fibre (W ⟨i, by omega⟩) := by
    simp [v,hi]
  refine modulus_le_closed_odd_unit_walk v ?_ ?_ oddLength
  · intro i hi
    rw [live (i+1) (by omega), live i (by omega)]
    exact projectEdge _ _ (steps ⟨i,by omega⟩ ⟨i+1,by omega⟩ rfl)
  · rw [live k (le_refl _), live 0 (Nat.zero_le _)]
    have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) = Fin.last k := Fin.ext rfl
    have hfirst : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k+1)) = 0 := Fin.ext (by simp)
    exact (congrArg (fun j => fibre (W j)) hlast).trans
      (closed.trans (congrArg (fun j => fibre (W j)) hfirst.symm))

end DenseVTSpanning
