module

public import SL_RequestSigns

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

def blockFaultDefect {n : ℕ} (P : Partition n) (F : Finset (V n)) (s : V n → Bool)
    (b : Fin P.r) : ℤ := ∑ u ∈ F, if P.block u = b then -Sign (s u) else 0

/-- A physical fault costs at most one unit of total signed block defect,
also after any blockwise reversal of the signs. -/
theorem block_fault_defect_norm {n : ℕ} (P : Partition n) (F : Finset (V n)) (s : V n → Bool) :
    (∑ b, (blockFaultDefect P F s b).natAbs) ≤ F.card := by
  have each (b : Fin P.r) : |blockFaultDefect P F s b| ≤
      ∑ u ∈ F, (if P.block u = b then 1 else 0 : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro u _
    by_cases hb : P.block u = b <;> cases hs : s u <;> simp [hb,Sign,hs]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun b _ => each b)
  rw [Finset.sum_comm (s := Finset.univ) (t := F) (f := fun b u => if P.block u = b then (1:ℤ) else 0)] at h
  have hc (z : ℤ) : (z.natAbs : ℤ) = |z|  := by
    cases z with
    | ofNat n => simp
    | negSucc n =>
      rw [abs_of_neg (by omega)]
      simp <;> omega
  have hh : ((∑ b, (blockFaultDefect P F s b).natAbs : ℕ) : ℤ) ≤ (F.card : ℤ) := by
    simpa [Nat.cast_sum,hc] using h
  exact_mod_cast hh

/-- In a balanced colouring the sum of the block defects is exactly the
surviving imbalance in the frozen compatibility predicate. -/
theorem block_fault_defect_total {n : ℕ} (P : Partition n) (F : Finset (V n)) (s : V n → Bool)
    (hfull : ∑ u, Sign (s u) = 0) :
    ∑ b, blockFaultDefect P F s b = Imbalance F s := by
  simp only [blockFaultDefect,Finset.sum_comm (s := Finset.univ) (t := F)
    (f := fun b u => if P.block u = b then -Sign (s u) else 0)]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_neg_distrib]
  have he : (∑ u ∈ F, Sign (s u)) + Imbalance F s = ∑ u, Sign (s u) := by
    have hf : (∑ u ∈ F, Sign (s u)) = ∑ u, if u ∈ F then Sign (s u) else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [hf,Imbalance,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ F <;> simp [hu]
  omega

/-- Equal fine cells have zero total sign for any independent gauge on the
blocks. This includes the identity gauge and both global bipartite gauges. -/
theorem paired_gauge_total_sign {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n} {α : ℝ}
    (hP : Admissible α G P) (hp : P.paired = true) (flip : Fin P.r → Bool) :
    ∑ u, Sign (if flip (P.block u) then !(P.side u) else P.side u) = 0 := by
  let s (u : V n) := if flip (P.block u) then !(P.side u) else P.side u
  have raw (b : Fin P.r) : (∑ u, (if P.block u = b then Sign (P.side u) else 0)) = 0 := by
    have bal := hP.2.2.2.2.1 hp b
    have pos (c : Bool) : (∑ u, (if P.block u = b ∧ P.side u = c then 1 else 0 : ℤ)) =
        ((Finset.univ.filter (fun u => P.block u = b ∧ P.side u = c)).card : ℤ) := by simp
    have split (u : V n) : (if P.block u = b then Sign (P.side u) else 0) =
        (if P.block u = b ∧ P.side u = true then 1 else 0 : ℤ) -
        (if P.block u = b ∧ P.side u = false then 1 else 0 : ℤ) := by
      by_cases hb : P.block u = b <;> cases h : P.side u <;> simp [hb,h,Sign]
    simp_rw [split]
    rw [Finset.sum_sub_distrib,pos,pos,bal,sub_self]
  have signed (b : Fin P.r) : (∑ u, (if P.block u = b then Sign (s u) else 0)) = 0 := by
    cases hb : flip b with
    | false =>
      convert raw b using 1
      apply Finset.sum_congr rfl
      intro u _
      by_cases he : P.block u = b <;> simp [s,he,hb]
    | true =>
      calc
        _ = ∑ u, -(if P.block u = b then Sign (P.side u) else 0) := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases he : P.block u = b <;> cases h : P.side u <;> simp [s,he,hb,h,Sign]
        _ = 0 := by rw [Finset.sum_neg_distrib,raw,neg_zero]
  calc
    (∑ u, Sign (s u)) = ∑ u, ∑ b : Fin P.r, if P.block u = b then Sign (s u) else 0 := by simp
    _ = ∑ b : Fin P.r, ∑ u, if P.block u = b then Sign (s u) else 0 := Finset.sum_comm
    _ = 0 := by simp_rw [signed]; simp

end
end DenseVTSpanning
