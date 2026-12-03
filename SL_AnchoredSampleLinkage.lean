module

public import SL_SampledIndexLinkage
public import SL_RectangleAnchors

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- An anchor can add at most one new neighbour to an old degree. This
bound also applies to a vertex which is itself outside the old sample. -/
private theorem filter_univ_le_filter_add_missing {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (P : V → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card ≤ (S.filter P).card + (Fintype.card V - S.card) := by
  have sub : Finset.univ.filter P ⊆ S.filter P ∪ (Finset.univ \ S) := by
    intro z hz
    by_cases hs : z ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,(Finset.mem_filter.mp hz).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hs⟩)
  simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ] using
    (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

/-- Restore the reserved indices to a sampled layer before routing. The
sample rectangle and the degrees of all vertices *into the sample* suffice.
The old row and column index sets can differ after a new matching. The prescribed terminals
may belong to the newly adjoined part. -/
theorem anchored_sheets_spanning_linkage : ∃ H : ℝ, 0 < H ∧
    ∀ {V U I : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] [Fintype I] [DecidableEq I]
      (R : U → U → Prop) (e f : V ↪ U) (S T : Finset V)
      (ends : I × Bool ↪ V) (r : I) (x δ : ℝ),
      0 < x → x ≤ 1 → x/2 ≤ δ → δ ≤ x →
      H ≤ x^6*S.card → (Fintype.card V : ℝ) ≤ (1+narrowSampleGain x/8)*S.card →
      TwoSidedRectangle R (S.map e) (T.map f) (narrowSampleGain x)
        (narrowSampleMass x) (narrowSampleWindow x) →
      (∀ i, neighborCountRange (T.map f) (R (e i)) δ 2) →
      (∀ j, neighborCountRange (S.map e) (fun u => R u (f j)) δ 2) →
      ((Fintype.card I-1:ℕ):ℝ) ≤ (narrowSampleGain x/2)^2*Fintype.card V/128 →
      ∃ body : I → List V,
        (∀ i, (prescribedPathVertices ends body i).IsChain (fun u v => R (e v) (f u)) ∧
          (prescribedPathVertices ends body i).Nodup) ∧
        (∀ v, ∃! i, v ∈ prescribedPathVertices ends body i) ∧
        ∀ i, i ≠ r → (body i).length = 4*hamiltonLadderIndex (narrowSampleGain x/2) := by
  obtain ⟨H,hH,pay⟩ := sixth_order_pays_local_linkage ((1/(10240*32768))/2)
    ((1/(655360*32768))/2) (1/8) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨H,hH,?_⟩
  intro V U I _ _ _ _ _ R e f S T ends r x δ hx hx1 hlo hhi hsize hnew rect rows cols count
  classical
  let m := Fintype.card V
  let D := fun u v => R (e v) (f u)
  let a := min (4*x) 1
  change (m:ℝ) ≤ (1+narrowSampleGain x/8)*S.card at hnew
  have sm : S.card ≤ m := Finset.card_le_univ S
  have smr : (S.card : ℝ) ≤ m := Nat.cast_le.mpr sm
  have s0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have gx : narrowSampleGain x ≤ x := by dsimp [narrowSampleGain]; linarith only [hx.le]
  have half : (m:ℝ) ≤ 2*S.card := by
    nlinarith only [hnew,mul_le_mul_of_nonneg_right (gx.trans hx1) s0,s0]
  have added : (m:ℝ) - S.card ≤ x*S.card := by
    nlinarith only [hnew,mul_le_mul_of_nonneg_right gx s0,mul_nonneg hx.le s0]
  have balance : S.card = T.card := by simpa only [Finset.card_map] using rect.1
  have old := rectangle_pullback R e f S T _ _ _ rect
  have big := rectangle_adjoin_anchors _ S Finset.univ T Finset.univ (Finset.subset_univ _)
    (Finset.subset_univ _) rfl (narrowSampleGain x) (narrowSampleMass x) (narrowSampleWindow x)
    (by dsimp [narrowSampleWindow]; positivity) (by dsimp [narrowSampleWindow]; linarith only [hx1])
    (by dsimp [narrowSampleGain]; positivity)
    (by dsimp [narrowSampleGain,narrowSampleWindow]; linarith only [hx.le])
    (by dsimp [narrowSampleMass]; positivity) (by simpa only [Finset.card_univ] using hnew) old
  have tc := rectangle_transpose _ Finset.univ _ _ _ big
  have fromR (v : V) : (S.card:ℝ)*(δ/2) ≤ ((T.filter (fun u => D u v)).card:ℝ) := by
    simpa [neighborCountRange,D,Finset.filter_map,Function.comp_def,← balance] using (rows v).1
  have fromC (u : V) : (S.card:ℝ)*(δ/2) ≤ ((S.filter (D u)).card:ℝ) ∧
      ((S.filter (D u)).card:ℝ) ≤ (S.card:ℝ)*(3*δ) := by
    simpa [neighborCountRange,D,Finset.filter_map,Function.comp_def,show (2:ℝ)+1=3 by norm_num] using cols u
  have low (Q : Finset V) (P : V → Prop) [DecidablePred P]
      (h : (S.card:ℝ)*(δ/2) ≤ ((Q.filter P).card:ℝ)) :
      ((1/8)*x)*m ≤ ((Finset.univ.filter P).card:ℝ) := by
    have hsub : Q.filter P ⊆ Finset.univ.filter P := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
    nlinarith only [h,(Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub),
      mul_le_mul_of_nonneg_right hlo s0,mul_le_mul_of_nonneg_left half hx.le]
  have upper (u : V) : ((Finset.univ.filter (D u)).card:ℝ) ≤ a*m := by
    have bound := (Nat.cast_le (α := ℝ)).mpr (filter_univ_le_filter_add_missing S (D u))
    rw [Nat.cast_add,Nat.cast_sub sm] at bound
    change _ ≤ min (4*x) 1 * (m:ℝ)
    rw [min_mul_of_nonneg _ _ m0]
    apply le_min
    · nlinarith only [bound,(fromC u).2,added,mul_le_mul_of_nonneg_right hhi s0,
        mul_le_mul_of_nonneg_left smr hx.le]
    · simpa only [one_mul] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (Finset.univ.filter (D u)))
  have xx : x^2 ≤ x := by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  apply uniform_local_spanning_linkage D ends r (narrowSampleGain x/2) (narrowSampleMass x/2)
    (2*narrowSampleWindow x) ((1/8)*x) a (by dsimp [narrowSampleMass]; positivity)
    (by dsimp [narrowSampleGain,narrowSampleMass]; nlinarith only [xx,hx.le])
    (by dsimp [narrowSampleGain,narrowSampleWindow]; linarith only [hx.le])
    (by dsimp [narrowSampleWindow]; linarith only [hx.le])
    (le_min (by linarith only [hx.le]) (by linarith only [hx1])) (min_le_right _ _)
    tc (fun u => low S _ (fromC u).1) (fun v => low T _ (fromR v)) upper count
  have hbig := hsize.trans (mul_le_mul_of_nonneg_left smr (show 0 ≤ x^6 by positivity))
  have hp := pay x a m hx hx1 (min_le_left _ _) hbig
  rw [show narrowSampleGain x/2 = ((1/(10240*32768))/2)*x by dsimp [narrowSampleGain]; ring,
    show narrowSampleMass x/2 = ((1/(655360*32768))/2)*x^2 by dsimp [narrowSampleMass]; ring]
  exact hp

/-- Specialization for a single set of intact indices before anchoring. -/
theorem anchored_sample_spanning_linkage : ∃ H : ℝ, 0 < H ∧
    ∀ {V U I : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] [Fintype I] [DecidableEq I]
      (R : U → U → Prop) (e f : V ↪ U) (S : Finset V)
      (ends : I × Bool ↪ V) (r : I) (x δ : ℝ),
      0 < x → x ≤ 1 → x/2 ≤ δ → δ ≤ x →
      H ≤ x^6*S.card → (Fintype.card V : ℝ) ≤ (1+narrowSampleGain x/8)*S.card →
      TwoSidedRectangle R (S.map e) (S.map f) (narrowSampleGain x)
        (narrowSampleMass x) (narrowSampleWindow x) →
      (∀ i, neighborCountRange (S.map f) (R (e i)) δ 2) →
      (∀ j, neighborCountRange (S.map e) (fun u => R u (f j)) δ 2) →
      ((Fintype.card I-1:ℕ):ℝ) ≤ (narrowSampleGain x/2)^2*Fintype.card V/128 →
      ∃ body : I → List V,
        (∀ i, (prescribedPathVertices ends body i).IsChain (fun u v => R (e v) (f u)) ∧
          (prescribedPathVertices ends body i).Nodup) ∧
        (∀ v, ∃! i, v ∈ prescribedPathVertices ends body i) ∧
        ∀ i, i ≠ r → (body i).length = 4*hamiltonLadderIndex (narrowSampleGain x/2) := by
  obtain ⟨H,hH,link⟩ := anchored_sheets_spanning_linkage
  refine ⟨H,hH,?_⟩
  intro V U I _ _ _ _ _ R e f S ends r x δ
  exact link R e f S S ends r x δ

end
end DenseVTSpanning
