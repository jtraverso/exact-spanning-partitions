module

public import SL_CHSBlocks
public import SL_StrongCover

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- One partition witnesses the frozen statements, the full CHS profile, the
seven-eighths degree guarantee and the improved bound on the number of blocks. -/
theorem host_strong_invariant_partition {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    (hG : Host α G) (ha : 0 < α) (hn : 0 < n) :
    ∃ (d : ℕ) (P : Partition n) (k : ℕ),
      (∀ u, G.degree u = d) ∧ Admissible α G P ∧ TruncatedCuts α (1/80) G P ∧
      7*(d : ℝ)/8 ≤ k ∧ k ≤ d ∧ (∀ u, CoreDegree G P u = k) ∧
      (P.r : ℝ)*α ≤ 8/7 ∧ StrongCoverCuts G P d := by
  classical
  let u : V n := ⟨0,hn⟩
  let d := G.degree u
  have hAd : α * (n : ℝ) ≤ d := hG.2.2 u
  have hd : 0 < d := Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos ha (Nat.cast_pos.mpr hn)) hAd)
  have heq (v : V n) : G.degree v = d := by
    obtain ⟨f,hf,hx⟩ := hG.2.1 u v
    let e : G ≃g G := {toEquiv := f, map_rel_iff' := by intro a b; exact hf a b}
    exact (congrArg (fun z : V n => G.degree z) hx.symm).trans (e.degree_eq u)
  letI : Nonempty (V n × Bool) := ⟨(u,false)⟩
  have hl := chs_labels_of_transitive_regular (structuralDoubleCover G) d hd
    (doubleCover_transitive hG) (fun x => (doubleCover_degree G x).trans (heq x.1))
  obtain ⟨P,k,hp⟩ := strong_structure_of_cover_labels hG ha hn hAd hl
  exact ⟨d,P,k,heq,hp⟩

end
end DenseVTSpanning
