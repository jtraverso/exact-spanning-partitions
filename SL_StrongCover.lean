module

public import SL_CoverHost

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- The full CHS smaller-side boundary on the physical partition, with ambient
degree d and no factor depending on the number of blocks. -/
def StrongCoverCuts {n : ℕ} (G : SimpleGraph (V n)) (P : Partition n) (d : ℕ) : Prop := by
  classical
  exact ∀ (x : V n × Bool) (S : Finset (V n × Bool)),
    let B := Finset.univ.filter (SameLift P x)
    let T := B \ S
    S ⊆ B → min ((d : ℝ) * ((min S.card T.card : ℕ) : ℝ)/4) ((d : ℝ)^2/80) ≤
      (((S.product T).filter (fun xy => LiftAdj G xy.1 xy.2)).card : ℝ)

private def productCoverAut {n : ℕ} (G : SimpleGraph (V n)) (f : Equiv.Perm (V n))
    (hf : IsAut G f) (e : Equiv.Perm Bool) :
    structuralDoubleCover G ≃g structuralDoubleCover G where
  toEquiv := Equiv.prodCongr f e
  map_rel_iff' := by
    intro x y
    exact (not_congr e.injective.eq_iff).and (hf x.1 y.1)

/-- The retained degree and the unscaled smaller-side boundary hold on the
same admissible physical partition. Its block count is at most 8/(7α). -/
theorem strong_structure_of_cover_labels {n d : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    (hG : Host α G) (ha : 0 < α) (hn : 0 < n) (hAd : α * (n : ℝ) ≤ d)
    (hlabels : CHSLabels (structuralDoubleCover G) d) :
    ∃ (P : Partition n) (k : ℕ), Admissible α G P ∧ TruncatedCuts α (1/80) G P ∧
      7*(d : ℝ)/8 ≤ k ∧ k ≤ d ∧ (∀ u, CoreDegree G P u = k) ∧
      (P.r : ℝ)*α ≤ 8/7 ∧ StrongCoverCuts G P d := by
  classical
  obtain ⟨q,k,hinv,h78,hkd,hreg,hcut⟩ := hlabels
  let Q (u : V n) (b : Bool) := q (u,b)
  have hp : 0 < (d : ℝ) := lt_of_lt_of_le (mul_pos ha (Nat.cast_pos.mpr hn)) hAd
  have hk : 0 < k := Nat.cast_pos.mp (show (0:ℝ) < k by linarith)
  have hflip (u v : V n) (b c : Bool) : Q u b = Q v c ↔ Q u (!b) = Q v (!c) := by
    let e := productCoverAut G (Equiv.refl _) (fun _ _ => Iff.rfl) (Equiv.swap false true)
    have h := (hinv e (u,b) (v,c)).symm
    change q (u,b) = q (v,c) ↔ q (u,Equiv.swap false true b) = q (v,Equiv.swap false true c) at h
    cases b <;> cases c <;> simpa [Q] using h
  have hAut (e : Equiv.Perm (V n)) (he : IsAut G e) (u v : V n) (b c : Bool) :
      Q (e u) b = Q (e v) c ↔ Q u b = Q v c :=
    hinv (productCoverAut G e he (Equiv.refl _)) (u,b) (v,c)
  obtain ⟨P,hs,hcls,hP⟩ := project_invariant_cover_labels hG Q hflip hAut
  have hcore (u : V n) : CoreDegree G P u = k :=
    (coreDegree_eq_coverClassDegree G P Q hcls u).trans (hreg (u,false))
  have hstrong : StrongCoverCuts G P d := by
    intro x S
    have hB : Finset.univ.filter (SameLift P x) =
        Finset.univ.filter (fun z : V n × Bool => q x = q z) := by
      apply Finset.ext
      intro z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcls x.1 z.1 x.2 z.2
    have hE (T : Finset (V n × Bool)) : (S.product T).filter
        (fun z => (structuralDoubleCover G).Adj z.1 z.2) =
        (S.product T).filter (fun z => LiftAdj G z.1 z.2) := by
      apply Finset.ext
      intro z
      simp only [Finset.mem_filter]
      rfl
    dsimp only
    rw [hB]
    intro hsB
    exact (hcut x S hsB).trans_eq (congrArg (fun A : Finset ((V n × Bool) × (V n × Bool)) =>
      (A.card : ℝ)) (hE _))
  have hr : 0 < P.r := lt_of_le_of_lt (Nat.zero_le _) (P.block (⟨0, hn⟩ : Fin n)).isLt
  have htr := truncatedCuts_of_chs hr hAd (fun u => (hcore u).le.trans hkd) hstrong
  have hcard : (P.r : ℝ) * k ≤ n := by
    exact_mod_cast coarse_count_of_core_degree hs (fun u => (hcore u).ge)
  have hnumber : (P.r : ℝ)*α ≤ 8/7 := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
    nlinarith only [hcard, mul_le_mul_of_nonneg_left
      (show 7*(α*(n:ℝ))/8 ≤ k by linarith) (Nat.cast_nonneg P.r : (0:ℝ) ≤ P.r)]
  refine ⟨P,k,?_,htr,h78,hkd,hcore,hnumber,hstrong⟩
  exact admissible_of_degree_and_cuts hn ha (by norm_num) hr hs hP
    (fun hpair i => paired_sides_equal_of_core_degree P hpair hk hcore i)
    hk (by linarith) hcore htr

end
end DenseVTSpanning
