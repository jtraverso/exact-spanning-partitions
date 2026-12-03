module

public import SL_F03Statements

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators

/-- The two sides of a paired block have equal size as soon as all its internal
degrees are the same positive number. Count internal edges from each side. -/
theorem paired_sides_equal_of_core_degree {n d : ℕ} {G : SimpleGraph (V n)}
    (P : Partition n) (hp : P.paired = true) (hd : 0 < d)
    (hdeg : ∀ u, CoreDegree G P u = d) (i : Fin P.r) :
    (Finset.univ.filter (fun u => P.block u = i ∧ P.side u = true)).card =
      (Finset.univ.filter (fun u => P.block u = i ∧ P.side u = false)).card := by
  classical
  let cell (b : Bool) := Finset.univ.filter (fun u => P.block u = i ∧ P.side u = b)
  let w (u v : V n) : ℕ := if G.Adj u v then 1 else 0
  have hw (u v : V n) : w u v = w v u := by simp only [w, G.adj_comm u v]
  have row (b : Bool) (u : V n) (hu : u ∈ cell b) :
      (∑ v ∈ cell (!b), w u v) = d := by
    obtain ⟨hui, hus⟩ := (Finset.mem_filter.mp hu).2
    rw [← hdeg u]
    change (∑ v ∈ cell (!b), if G.Adj u v then (1 : ℕ) else 0) =
      (Finset.univ.filter (fun v => G.Adj u v ∧ Internal P u v)).card
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    apply Finset.ext
    intro v
    change v ∈ (cell (!b)).filter (G.Adj u) ↔
      v ∈ Finset.univ.filter (fun z : V n => G.Adj u z ∧ Internal P u z)
    have hcomp : P.side v = !b ↔ P.side u ≠ P.side v := by
      rw [hus]
      cases b <;> cases P.side v <;> decide
    constructor
    · intro hv0
      obtain ⟨hvCell, hadj⟩ := Finset.mem_filter.mp hv0
      obtain ⟨hv, hside⟩ := (Finset.mem_filter.mp hvCell).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj,
        hui.trans hv.symm, fun _ => hcomp.mp hside⟩
    · intro hv0
      obtain ⟨hadj, hblock, hside⟩ := (Finset.mem_filter.mp hv0).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hblock.symm.trans hui, hcomp.mpr (hside hp)⟩, hadj⟩
  have count (b : Bool) :
      (∑ u ∈ cell b, ∑ v ∈ cell (!b), w u v) = (cell b).card * d := by
    calc
      _ = ∑ _u ∈ cell b, d := Finset.sum_congr rfl (row b)
      _ = _ := by simp
  have h : (cell true).card * d = (cell false).card * d := calc
    _ = ∑ u ∈ cell true, ∑ v ∈ cell false, w u v := (count true).symm
    _ = ∑ v ∈ cell false, ∑ u ∈ cell true, w u v := Finset.sum_comm
    _ = ∑ v ∈ cell false, ∑ u ∈ cell true, w v u :=
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hw u v
    _ = _ := count false
  exact Nat.eq_of_mul_eq_mul_right hd h

/-- Degree in the actual induced cover class containing the lower lift of u. -/
noncomputable def coverClassDegree {n : ℕ} (G : SimpleGraph (V n)) (q : V n → Bool → ℕ)
    (u : V n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun z : V n × Bool =>
    q u false = q z.1 z.2 ∧ LiftAdj G (u,false) z)).card

/-- Projection identifies physical core neighbours bijectively with the
neighbours of the lower lift in its cover block. -/
theorem coreDegree_eq_coverClassDegree {n : ℕ} (G : SimpleGraph (V n))
    (P : Partition n) (q : V n → Bool → ℕ)
    (hclass : ∀ u v b c, SameLift P (u,b) (v,c) ↔ q u b = q v c) (u : V n) :
    CoreDegree G P u = coverClassDegree G q u := by
  classical
  have hsheet (v : V n) : SameLift P (u,false) (v,true) ↔ Internal P u v := by
    change (P.block u = P.block v ∧
      (P.paired = true → (false = P.side u ↔ true = P.side v))) ↔
      P.block u = P.block v ∧ (P.paired = true → P.side u ≠ P.side v)
    cases hx : P.side u <;> cases hy : P.side v <;> simp
  unfold CoreDegree coverClassDegree
  refine Finset.card_bij (fun v _ => (v,true)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hA, hI⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hclass u v false true).mp ((hsheet v).mpr hI), (show false ≠ true by decide), hA⟩
  · intro v _ w _ hvw
    exact congrArg Prod.fst hvw
  · rintro ⟨v,b⟩ hv
    obtain ⟨hQ, hn, hA⟩ := (Finset.mem_filter.mp hv).2
    cases b
    · exact False.elim (hn rfl)
    · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, ?_⟩, rfl⟩
      exact (hsheet v).mp ((hclass u v false true).mpr hQ)

end DenseVTSpanning
