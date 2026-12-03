module

public import SL_CoverStructure

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Finite-label formulation of the CHS block conclusion at ε = 1/8. -/
def CHSLabels {X : Type*} [Fintype X] [DecidableEq X] (H : SimpleGraph X) (d : ℕ) : Prop := by
  classical
  exact ∃ (q : X → ℕ) (k : ℕ),
    (∀ (e : H ≃g H) x y, q (e x) = q (e y) ↔ q x = q y) ∧
    7 * (d : ℝ) / 8 ≤ k ∧ k ≤ d ∧
    (∀ x, (Finset.univ.filter (fun y => q x = q y ∧ H.Adj x y)).card = k) ∧
    ∀ (x : X) (S : Finset X),
      let B := Finset.univ.filter (fun z => q x = q z)
      let T := B \ S
      S ⊆ B → min ((d : ℝ) * ((min S.card T.card : ℕ) : ℝ) / 4) ((d : ℝ)^2/80) ≤
        (((S.product T).filter (fun xy => H.Adj xy.1 xy.2)).card : ℝ)

def structuralDoubleCover {n : ℕ} (G : SimpleGraph (V n)) : SimpleGraph (V n × Bool) where
  Adj := LiftAdj G
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def coverBaseLift {n : ℕ} (G : SimpleGraph (V n)) (e : Equiv.Perm (V n))
    (he : IsAut G e) : structuralDoubleCover G ≃g structuralDoubleCover G where
  toEquiv := Equiv.prodCongr e (Equiv.refl Bool)
  map_rel_iff' := by
    intro x y
    exact Iff.and Iff.rfl (he x.1 y.1)

private def sheetInvolution : Equiv.Perm Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro b; cases b <;> rfl

private def coverSheetLift {n : ℕ} (G : SimpleGraph (V n)) :
    structuralDoubleCover G ≃g structuralDoubleCover G where
  toEquiv := Equiv.prodCongr (Equiv.refl (V n)) sheetInvolution
  map_rel_iff' := by
    intro x y
    change (Bool.not x.2 ≠ Bool.not y.2 ∧ G.Adj x.1 y.1) ↔ x.2 ≠ y.2 ∧ G.Adj x.1 y.1
    cases hx : x.2 <;> cases hy : y.2 <;> simp

theorem doubleCover_transitive {n : ℕ} {G : SimpleGraph (V n)} {α : ℝ} (h : Host α G)
    (x y : V n × Bool) :
    ∃ e : structuralDoubleCover G ≃g structuralDoubleCover G, e x = y := by
  obtain ⟨e, he, hxy⟩ := h.2.1 x.1 y.1
  by_cases hs : x.2 = y.2
  · exact ⟨coverBaseLift G e he, Prod.ext hxy hs⟩
  · refine ⟨(coverBaseLift G e he).trans (coverSheetLift G), Prod.ext hxy ?_⟩
    change Bool.not x.2 = y.2
    cases hx : x.2 <;> cases hy : y.2 <;> simp_all

/-- The map v ↦ (v,!b) is a bijection on neighbour sets. -/
theorem doubleCover_degree {n : ℕ} (G : SimpleGraph (V n)) (x : V n × Bool) :
    (Finset.univ.filter ((structuralDoubleCover G).Adj x)).card = G.degree x.1 := by
  classical
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  symm
  refine Finset.card_bij (fun v _ => (v, !x.2)) ?_ ?_ ?_
  · intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hv).2⟩
    change x.2 ≠ !x.2
    cases x.2 <;> decide
  · intro v _ w _ h
    exact congrArg Prod.fst h
  · rintro ⟨v,b⟩ hv
    obtain ⟨hs, hA⟩ := (Finset.mem_filter.mp hv).2
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩, Prod.ext rfl ?_⟩
    change x.2 ≠ b at hs
    cases hx : x.2 <;> cases b <;> simp_all

/-- Instantiate the invariant-cover block theorem on the actual double cover of
a dense host. The same partition meets the frozen admissibility and cut predicates. -/
theorem host_structure_of_cover_chs {n : ℕ} {G : SimpleGraph (V n)} {α : ℝ}
    (hG : Host α G) (ha : 0 < α) (hn : 0 < n)
    (hchs : ∀ (d : ℕ), 0 < d →
      (∀ x y, ∃ e : structuralDoubleCover G ≃g structuralDoubleCover G, e x = y) →
      (∀ x, (Finset.univ.filter ((structuralDoubleCover G).Adj x)).card = d) →
      CHSLabels (structuralDoubleCover G) d) :
    ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α (1/80) G P := by
  classical
  let u : V n := ⟨0,hn⟩
  let d := G.degree u
  have hAd : α * (n : ℝ) ≤ d := hG.2.2 u
  have hdp : 0 < (d : ℝ) := lt_of_lt_of_le (mul_pos ha (Nat.cast_pos.mpr hn)) hAd
  have hdeg (x : V n × Bool) : (Finset.univ.filter ((structuralDoubleCover G).Adj x)).card = d := by
    rw [doubleCover_degree]
    obtain ⟨f,hf,hx⟩ := hG.2.1 u x.1
    let e : G ≃g G := {toEquiv := f, map_rel_iff' := by intro a b; exact hf a b}
    have he := e.degree_eq u
    change G.degree (f u) = d at he
    exact (congrArg (fun v : V n => G.degree v) hx.symm).trans he
  obtain ⟨q,k,hinv,h78,hkd,hreg,hcut⟩ := hchs d (Nat.cast_pos.mp hdp) (doubleCover_transitive hG) hdeg
  let Q : V n → Bool → ℕ := fun v b => q (v,b)
  have hpos : 0 < k := Nat.cast_pos.mp (show (0:ℝ) < k by linarith)
  refine structure_of_labelled_cover hG ha hn Q ?_ ?_ hAd hpos (by linarith) hkd ?_ ?_
  · intro u v b c
    exact (hinv (coverSheetLift G) (u,b) (v,c)).symm
  · intro f hf u v b c
    exact hinv (coverBaseLift G f hf) (u,b) (v,c)
  · intro v
    exact hreg (v,false)
  · intro x S
    have hB : Finset.univ.filter (fun z : V n × Bool => Q x.1 x.2 = Q z.1 z.2) =
        Finset.univ.filter (fun z => q x = q z) := by
      apply Finset.ext
      intro z
      simp [Q]
    have hE (T : Finset (V n × Bool)) : (S.product T).filter
        (fun z => (structuralDoubleCover G).Adj z.1 z.2) =
        (S.product T).filter (fun z => LiftAdj G z.1 z.2) := by
      apply Finset.ext
      intro z
      simp only [Finset.mem_filter]
      rfl
    dsimp only
    rw [hB]
    intro hs
    exact (hcut x S hs).trans_eq (congrArg (fun A : Finset ((V n × Bool) × (V n × Bool)) =>
      (A.card : ℝ)) (hE _))

end
end DenseVTSpanning
