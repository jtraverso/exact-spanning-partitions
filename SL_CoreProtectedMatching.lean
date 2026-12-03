module

public import SL_HostCoreRectangles
public import SL_RectangleMatching

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- The initial mate bijection can be chosen in the actual graph avoiding
all faulty edges and the protected product. The sheets are those of the
fixed structural partition. Vertex faults can be protected before their
mates are removed from the index pool. -/
theorem physical_sheet_protected_matching {n d k : ℕ} {G J : SimpleGraph (V n)}
    {P : Partition n} {F : Finset (V n)} {extra : ℕ} {ε : ℝ}
    (hcut : StrongCoverCuts G P d) (hkd : k ≤ d) (hk : 0 < k)
    (hdegree : ∀ u, CoreDegree G P u = k) (hbudget : Budget ε P G F J extra)
    (x : V n × Bool) (S T : Finset (V n)) :
    let A := physicalSheet P x false
    let B := physicalSheet P x true
    let m := B.card
    let c := ε*n - ((F.card + extra : ℕ) : ℝ)
    let τ := coreRectangleWindow k m
    let β := coreRectangleMass k m
    (c+1)*m ≤ β*m^2/2 →
    2*τ*m + (max S.card T.card : ℕ) + c + 1 ≤ k →
    (S.card : ℝ)*T.card < (β/2)*m^2 →
    ∃ e : A ≃ B, ∀ u : A, G.Adj u.val (e u).val ∧ ¬ J.Adj u.val (e u).val ∧
        ¬ (u.val ∈ S ∧ (e u).val ∈ T) := by
  classical
  intro A B m c τ β hmass hslack hprot
  let g := coreRectangleGain k m
  have bal : A.card = m := physical_sheet_card_eq P hk hdegree x
  obtain ⟨hkm,hrect⟩ := physical_sheet_core_rectangles hcut hkd hk hdegree x
  obtain ⟨hβ,hβg,hgτ,hτ,_⟩ := core_rectangle_parameter_bounds hk hkm
  change 0 < β at hβ
  change β ≤ g at hβg
  change g ≤ τ at hgτ
  change τ ≤ 1/16 at hτ
  obtain ⟨j,hj,hjε⟩ := budget_internal_degree_witness hbudget
  have hjc : (j : ℝ) ≤ c := by dsimp [c]; push_cast at hjε ⊢; linarith
  let R := survivingRectangleRelation G.Adj J.Adj (fun _ => none)
  have hroom (b : Bool) (u : V n) (hu : u ∈ physicalSheet P x b) :
      (physicalSheet P x (!b)).filter (fun v => G.Adj u v ∧ J.Adj u v) ⊆
        Finset.univ.filter (fun v => J.Adj u v ∧ Internal P u v) := by
    intro v hv
    obtain ⟨hv,_,hjv⟩ := Finset.mem_filter.mp hv
    rw [← physical_sheet_targets P x b u hu] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjv,(Finset.mem_filter.mp hv).2⟩
  have hrowfault (u : V n) (hu : u ∈ A) :
      (B.filter (fun v => G.Adj u v ∧ J.Adj u v)).card ≤ j :=
    (Finset.card_le_card (hroom false u hu)).trans (hj u)
  have hkeep : (1-g/4)*(A.card : ℝ) ≤ A.card := by
    nlinarith only [mul_nonneg (hβ.le.trans hβg) (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)]
  have hfault : ((j:ℝ)+1)*(A.card : ℝ) ≤ β*(A.card : ℝ)^2/2 := by
    rw [bal]
    exact (mul_le_mul_of_nonneg_right (add_le_add hjc (le_refl (1:ℝ))) (Nat.cast_nonneg m)).trans hmass
  have hr : TwoSidedRectangle R A B (g/2) (β/2) (2*τ) :=
    rectangle_restrict_faults G.Adj J.Adj (fun _ => none) A B A B (by rfl) (by rfl) bal
      g β τ (hβ.le.trans hβg) (by linarith) hβ.le ((hβ.le.trans hβg).trans hgτ) (by linarith)
      hkeep j hrowfault hfault hrect
  have hdeg (b : Bool) (u : V n) (hu : u ∈ physicalSheet P x b) :
      k ≤ ((physicalSheet P x (!b)).filter (R u)).card+j+1 := by
    have htar := physical_sheet_targets P x b u hu
    have aux := (retained_physical_row_degree G J P u (physicalSheet P x (!b)) (fun _ => False)
      j (by rw [htar]) (hj u) (by simp)).1
    rw [hdegree,htar] at aux
    simpa [R,survivingRectangleRelation] using aux
  have slack (Z : Finset (V n)) (hZ : Z.card ≤ max S.card T.card) (t : ℕ) (ht : k ≤ t+j+1) :
      (2*τ)*(A.card:ℝ)+Z.card ≤ (t:ℝ) := by
    have ht' : (k:ℝ) ≤ (t:ℝ)+j+1 := by exact_mod_cast ht
    have hZ' : (Z.card:ℝ) ≤ (max S.card T.card : ℕ) := Nat.cast_le.mpr hZ
    rw [bal]
    linarith only [hslack,hjc,ht',hZ']
  obtain ⟨e,he⟩ := rectangle_perfectMatching_avoid R A B S T (g/2) (β/2) (2*τ)
    (by have := hβ.le.trans hβg; positivity) hr
    (fun u hu => slack T (le_max_right _ _) _ (hdeg false u hu))
    (fun v hv => by
      have heq : A.filter (R v) = A.filter (fun u => R u v) := by
        ext u
        simp only [Finset.mem_filter]
        apply and_congr_right
        intro _
        simp [R,survivingRectangleRelation,G.adj_comm v u,J.adj_comm v u]
      exact (slack S (le_max_left _ _) _ (hdeg true v hv)).trans_eq
        (congrArg (fun U : Finset (V n) => (U.card : ℝ)) heq))
    (by simpa only [bal] using hprot)
  exact ⟨e,fun u => ⟨(he u).1.1,(he u).1.2.1,(he u).2⟩⟩

end
end DenseVTSpanning
