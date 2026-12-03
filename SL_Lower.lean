module

public import SL_F03Statements
public import SL_Blowup
public import SL_OddWalk

public section

namespace DenseVTSpanning

/-- Largest odd integer q not exceeding 2/a, with room for every proposed
threshold L ≤ 2/a−2. The period is at least five in the obstruction range. -/
theorem oddPeriodAtDensity {a : ℝ} (ha : 0 < a) (ha₂ : a ≤ 2/5)
    (L : ℕ) (hL : (L : ℝ) ≤ 2/a - 2) :
    ∃ q : ℕ, 5 ≤ q ∧ q % 2 = 1 ∧ a ≤ 2/(q : ℝ) ∧
      L < q ∧ (q : ℝ) ≤ 2/a ∧ 2/a < (q : ℝ) + 2 := by
  have hf : (5 : ℝ) ≤ 2/a := (le_div_iff₀ ha).2 (by linarith)
  let k : ℕ := ⌊(2/a-1)/2⌋₊
  have hlow : (k : ℝ) ≤ (2/a-1)/2 := Nat.floor_le (by linarith)
  have hhigh : (2/a-1)/2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : 2 ≤ k := by
    by_contra! h
    have hk' : k ≤ 1 := by omega
    have hk'' : (k : ℝ) ≤ 1 := by exact_mod_cast hk'
    linarith
  let q := 2*k+1
  have hqcast : (q : ℝ) = 2*(k : ℝ)+1 := by simp [q]
  have hq : 5 ≤ q := by dsimp [q]; omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqLow : (q : ℝ) ≤ 2/a := by linarith
  have hqHigh : 2/a < (q : ℝ)+2 := by linarith
  have hden : a ≤ 2/(q : ℝ) := by
    apply (le_div_iff₀ hqpos).2
    simpa [mul_comm] using (le_div_iff₀ ha).1 hqLow
  have hLr : (L : ℝ) < (q : ℝ) := by linarith
  exact ⟨q, hq, by dsimp [q]; omega, hden, by exact_mod_cast hLr, hqLow, hqHigh⟩

/-- The fault-free path and cycle obstruction gives the full lower target in
the independently stated challenge. -/
theorem e18Lower_proof : E18Lower := by
  classical
  intro a ha ha₂ L hL N
  obtain ⟨q, hq, hodd, hdens, hLq, _, _⟩ := oddPeriodAtDensity ha ha₂ L hL
  let s := N+2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hqn : q+q ≤ q*s := by
    simpa [Nat.mul_two] using Nat.mul_le_mul_left q hs
  have hsn : s ≤ q*s := by
    simpa using Nat.mul_le_mul_right s (by omega : 1 ≤ q)
  have hN : N ≤ q*s := (show N ≤ s by dsimp [s]; omega).trans hsn
  obtain ⟨G, fibre, u, v, hHost, hColour, huv, hfibre, hstep⟩ :=
    existsCycleBlowup q s hq hodd hs
  have hHost' : Host a G := by
    rcases hHost with ⟨hconn, haut, hdeg⟩
    refine ⟨hconn, haut, ?_⟩
    intro w
    exact (mul_le_mul_of_nonneg_right hdens (Nat.cast_nonneg (q*s) : (0:ℝ) ≤ (q*s : ℕ))).trans (hdeg w)
  let k := q-2
  have hk : k+2 = q := by dsimp [k]; omega
  have hpar : k%2=1 := by omega
  let R : Request (q*s) 2 :=
    ⟨![k+1, q*s-(k+1)], ![some (u,v), none]⟩
  have hsum : (k+1)+(q*s-(k+1)) = q*s := by omega
  have hterm : Terminals R = [u,v] := by
    simp [Terminals, R, List.ofFn_succ]
  have hcompat : Compatible G ∅ L R := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change L ≤ k+1
        omega
      · change L ≤ q*s-(k+1)
        omega
    · simpa [R, Fin.sum_univ_succ] using hsum
    · simp [hterm, huv]
    · intro w _
      simp
    · intro c hc
      exact False.elim (hColour ⟨c,hc⟩)
  refine ⟨q*s, hN, G, hHost', hColour, R, hcompat, ⟨u,v,rfl⟩, rfl, ?_⟩
  rintro ⟨W, _, _, hedges, hends⟩
  let w : Fin (k+1) → V (q*s) := W 0
  have e0 := hends (0 : Fin 2)
  change 2 ≤ k+1 ∧
    (∀ z : Fin (k+1), z.val = 0 → w z = u) ∧
    (∀ z : Fin (k+1), z.val+1 = k+1 → w z = v) at e0
  have hfirst : w 0 = u := e0.2.1 0 rfl
  have hlast : w (Fin.last k) = v := e0.2.2 _ rfl
  have hunit (i j : Fin (k+1)) (hij : i.val+1 = j.val) : G.Adj (w i) (w j) :=
    (hedges 0 i j hij).2.2.1
  have hclosed : fibre (w (Fin.last k)) = fibre (w 0) := by
    rw [hlast,hfirst]
    exact hfibre.symm
  have hbad := modulus_le_odd_projected_path G.Adj fibre hstep w hunit hclosed hpar
  omega

end DenseVTSpanning
