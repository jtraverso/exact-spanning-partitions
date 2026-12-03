module

public import SL_InvariantCuts

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- The coarse fibres must each have room for all internal neighbours of their
vertices. Summing over the fibres bounds the number of blocks. -/
theorem coarse_count_of_core_degree {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    {d : ℕ} (hsurj : Function.Surjective P.block) (hd : ∀ u, d ≤ CoreDegree G P u) :
    P.r * d ≤ n := by
  classical
  let fiber (i : Fin P.r) := Finset.univ.filter (fun v => P.block v = i)
  have hsize (i : Fin P.r) : d ≤ (fiber i).card := by
    obtain ⟨u, hu⟩ := hsurj i
    apply (hd u).trans
    apply Finset.card_le_card
    intro w hw
    have hw' : G.Adj u w ∧ Internal P u w := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.2.1.symm.trans hu⟩
  have hmaps : ((Finset.univ : Finset (V n)) : Set (V n)).MapsTo P.block
      (Finset.univ : Finset (Fin P.r)) := fun _ _ => Finset.mem_univ _
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin P.r))) (fun i _ => hsize i)
  calc
    P.r * d = ∑ _i : Fin P.r, d := by simp
    _ ≤ ∑ i : Fin P.r, (fiber i).card := hle
    _ = n := by simpa [fiber] using hsum.symm

/-- A represented invariant partition with balanced paired sides, positive
uniform internal degree and the required positive cut profile is admissible.
The block count and lifted connectivity are consequences of these data. -/
theorem admissible_of_degree_and_cuts {n d : ℕ} {α c : ℝ} {G : SimpleGraph (V n)}
    {P : Partition n} (hn : 0 < n) (ha : 0 < α) (hc : 0 < c) (hr : 0 < P.r)
    (hs : Function.Surjective P.block)
    (hinv : ∀ e : Equiv.Perm (V n), IsAut G e → ∀ u v,
      (P.block (e u) = P.block (e v) ↔ P.block u = P.block v) ∧
      (P.paired = true → P.block u = P.block v →
        (P.side (e u) = P.side (e v) ↔ P.side u = P.side v)))
    (hbal : P.paired = true → ∀ i : Fin P.r,
      (Finset.univ.filter (fun u => P.block u = i ∧ P.side u = true)).card =
      (Finset.univ.filter (fun u => P.block u = i ∧ P.side u = false)).card)
    (hd : 0 < d) (hhalf : α * (n : ℝ) / 2 ≤ (d : ℝ))
    (hdeg : ∀ u, CoreDegree G P u = d) (hcut : TruncatedCuts α c G P) :
    Admissible α G P := by
  have hcard := coarse_count_of_core_degree hs (fun u => (hdeg u).ge)
  have hbound : (P.r : ℝ) * d ≤ n := by exact_mod_cast hcard
  have hscale := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg P.r : (0:ℝ) ≤ P.r)
  have hprod : ((P.r : ℝ) * α) * (n : ℝ) ≤ 2 * n := by
    nlinarith only [hscale, hbound]
  have hnumber : (P.r : ℝ) * α ≤ 2 :=
    le_of_mul_le_mul_right hprod (Nat.cast_pos.mpr hn)
  refine ⟨hr, hnumber, hs, hinv, hbal, ⟨d, hd, hhalf, hdeg⟩, ?_⟩
  exact sameLift_reachable_of_truncatedCuts hn ha hc (fun u => (hdeg u).symm ▸ hd) hcut

end
end DenseVTSpanning
