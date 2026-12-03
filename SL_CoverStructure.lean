module

public import SL_CoreCount
public import SL_PairedBalance
public import SL_SheetProjection

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- The lower boundary profile on the original classes of the double cover.
Here d is the ambient degree, and each crossing edge is counted once. -/
def LabelCutBound {n : ℕ} (G : SimpleGraph (V n)) (q : V n → Bool → ℕ) (d : ℕ) : Prop := by
  classical
  exact ∀ (x : V n × Bool) (S : Finset (V n × Bool)),
    let B := Finset.univ.filter (fun z : V n × Bool => q x.1 x.2 = q z.1 z.2)
    let T := B \ S
    S ⊆ B → min ((d : ℝ) * ((min S.card T.card : ℕ) : ℝ) / 4) ((d : ℝ)^2 / 80) ≤
      (((S.product T).filter (fun xy => LiftAdj G xy.1 xy.2)).card : ℝ)

/-- An invariant cover partition of uniform retained degree with the CHS smaller-side
cut profile supplies both frozen structural predicates on one physical partition. -/
theorem structure_of_labelled_cover {n d k : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    (hG : Host α G) (ha : 0 < α) (hn : 0 < n)
    (q : V n → Bool → ℕ)
    (hflip : ∀ u v b c, q u b = q v c ↔ q u (!b) = q v (!c))
    (hAut : ∀ (e : Equiv.Perm (V n)), IsAut G e → ∀ u v b c,
      q (e u) b = q (e v) c ↔ q u b = q v c)
    (hAd : α * (n : ℝ) ≤ d) (hk : 0 < k) (hhalf : α * (n : ℝ) / 2 ≤ k)
    (hkd : k ≤ d)
    (hdeg : ∀ u, coverClassDegree G q u = k)
    (hcuts : LabelCutBound G q d) :
    ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α (1/80) G P := by
  obtain ⟨P, hs, hcls, hinv⟩ := project_invariant_cover_labels hG q hflip hAut
  have hr : 0 < P.r := lt_of_le_of_lt (Nat.zero_le _) (P.block (⟨0, hn⟩ : Fin n)).isLt
  have hcore (u : V n) : CoreDegree G P u = k :=
    (coreDegree_eq_coverClassDegree G P q hcls u).trans (hdeg u)
  have hcut : TruncatedCuts α (1/80) G P := by
    apply truncatedCuts_of_chs hr hAd (fun u => (hcore u).le.trans hkd)
    intro x S
    have hB : Finset.univ.filter (SameLift P x) =
        Finset.univ.filter (fun z : V n × Bool => q x.1 x.2 = q z.1 z.2) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcls x.1 z.1 x.2 z.2
    simpa only [hB] using hcuts x S
  exact ⟨P, admissible_of_degree_and_cuts hn ha (by norm_num) hr hs hinv
    (fun hp i => paired_sides_equal_of_core_degree P hp hk hcore i) hk hhalf hcore hcut, hcut⟩

end
end DenseVTSpanning
