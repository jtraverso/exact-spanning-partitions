module

public import SL_PhysicalGoodLayers
public import SL_ProjectedLayerCertificate
public import SL_GlobalLayerSampling
public import SL_RouterSheetWindow

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
open PermutationSampling
noncomputable section

/-- On a physical subpool the narrower middle window fits the minimum
sampled semidegree by a factor of 4096. One joint loss inequality pays
deletions and incident faults. Prescribed orders still cost H/t^6. -/
theorem sixth_power_router_sheet_layers (C : ℝ) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧
    ∀ {n d k : ℕ} {G J : SimpleGraph (V n)} {P : Partition n} {F : Finset (V n)}
      {extra : ℕ} {ε : ℝ}, StrongCoverCuts G P d → k ≤ d → 0 < k →
      (∀ u, CoreDegree G P u = k) → Budget ε P G F J extra →
      ∀ (x : V n × Bool) {I T : Type*} [Fintype I] [LinearOrder I] [Nonempty I]
      [Fintype T] [Nonempty T] (e f : I ↪ V n) (diag : V n → Option (V n)),
      (∀ u v z, z ∈ (diag u).toFinset → z ∈ (diag v).toFinset → u=v) →
      let A := physicalSheet P x false
      let B := physicalSheet P x true
      let m := B.card
      let t := (k:ℝ)/m
      let τ := t/131072
      let g := τ/160
      let β := t*τ/320
      let c := ε*n-((F.card+extra:ℕ):ℝ)
      let a := (k:ℝ)/(2*Fintype.card I)
      let R := survivingRectangleRelation G.Adj J.Adj diag
      Finset.univ.map e ⊆ A → Finset.univ.map f ⊆ B →
      Disjoint (Finset.univ.map e) F → Disjoint (Finset.univ.map f) F →
      ((m-Fintype.card I : ℕ):ℝ)+c+1 ≤ t^2*m/100000000 →
      ∀ (Z : T → Type*) [∀ i, Fintype (Z i)] (left right : ∀ i, Z i → V n) (sizes : T → ℕ),
      (∀ i z, left i z ∈ A \ F) → (∀ i z, right i z ∈ B \ F) →
      (∀ i, (Fintype.card (Z i) : ℝ) ≤ C*sizes i) →
      (∀ i, H/t^6 ≤ sizes i) → ∑ i, sizes i = Fintype.card I →
      4096*(2*(2*τ)) ≤ a/2 ∧
      ∃ W : T → Finset I, (∀ i, (W i).card = sizes i ∧ Disjoint ((W i).map e) F ∧
        Disjoint ((W i).map f) F ∧
        TwoSidedRectangle R ((W i).map e) ((W i).map f) ((g/2)/2) ((β/2)/64) (2*(2*τ)) ∧
        (∀ u, u ∈ (W i).map e ∨ u ∈ Set.range (left i) → neighborCountRange ((W i).map f) (R u) a 2) ∧
        (∀ v, v ∈ (W i).map f ∨ v ∈ Set.range (right i) →
          neighborCountRange ((W i).map e) (fun u => R u v) a 2)) ∧
        (∀ z, ∃! i, z ∈ W i) ∧
        (∀ u ∈ Finset.univ.map e, ∃! i, u ∈ (W i).map e) ∧
        (∀ v ∈ Finset.univ.map f, ∃! i, v ∈ (W i).map f) := by
  obtain ⟨c₀,H,_,hH,hthreshold⟩ :=
    sixth_power_layer_threshold (1/41943040) (1/83886080) (1/2) C (by norm_num) (by norm_num) (by norm_num) hC
  refine ⟨H,hH,?_⟩
  intro n d k G J P F extra ε hcut hkd hk hdeg hbudget x I T _ _ _ _ _ e f diag hdiag
    A B m t τ g β c a R he hf hFL hFR hloss Z _ left right sizes hL hR hA hs htotal
  have hkm := (physical_sheet_core_rectangles hcut hkd hk hdeg x).1
  change k ≤ m at hkm
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (hk.trans_le hkm)
  have ht : 0 < t := div_pos (Nat.cast_pos.mpr hk) hm
  have ht1 : t ≤ 1 := (div_le_one hm).mpr (Nat.cast_le.mpr hkm)
  have hbal : A.card = m := physical_sheet_card_eq P hk hdeg x
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hrect := physical_sheet_rectangle_at_window hcut hkd hk hdeg x τ hτ.le
    (show τ ≤ t/16 by dsimp only [τ]; linarith only [ht])
  have hgg : (1/41943040)*t ≤ g/2 := by dsimp only [g,τ]; linarith
  have hbb : (1/83886080)*t^2 ≤ β/2 := by dsimp only [β,τ]; apply le_of_eq; ring
  have hI : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : Fintype.card I ≤ m := by simpa only [Finset.card_map,Finset.card_univ] using Finset.card_le_card hf
  have haa : (1/2)*t ≤ a := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*Fintype.card I)).mpr
    have htm : t*m = (k:ℝ) := div_mul_cancel₀ _ hm.ne'
    linarith only [htm,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub : (Fintype.card I:ℝ) ≤ m) ht.le]
  have bounds (i : T) :=
    hthreshold t (g/2) (β/2) a (sizes i) (Fintype.card (Z i)) ht ht1 hgg hbb haa (hs i) (hA i)
  have any := bounds (Classical.choice (inferInstance : Nonempty T))
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hβg : β ≤ g := by
    dsimp only [β,g]
    linarith only [mul_le_mul_of_nonneg_right ht1 hτ.le,hτ.le]
  have hgτ : g ≤ τ := by dsimp only [g]; linarith only [hτ]
  have hτ4 : τ ≤ 1/4 := by dsimp only [τ]; linarith only [ht1]
  obtain ⟨j,_,hj⟩ := budget_internal_degree_witness hbudget
  have hc : 0 ≤ c := by
    dsimp only [c]
    push_cast at hj ⊢
    linarith only [hj,Nat.cast_nonneg j (α := ℝ)]
  obtain ⟨hkeep,hroom,hfault⟩ := router_sheet_loss_conditions (hk.trans_le hkm) hkm hsub c hc hloss
  refine ⟨?_,?_⟩
  · dsimp only [τ]
    linarith only [haa,ht]

  obtain ⟨W,hW,hcover,hcl,hcr⟩ := physical_good_layers_of_core G J P x F extra k ε hbudget hk hdeg
    diag hdiag e f he hf hFL hFR Z left right hL hR hroom g β τ hβ hβg hgτ hτ4
    hrect (by rw [hbal]; exact hkeep) (by rw [hbal]; exact hfault) sizes htotal _
    any.1 any.2.1 (fun i => (bounds i).2.2.2.2.1) _ any.2.2.1 any.2.2.2.1
    (fun i => (bounds i).2.2.2.2.2.1) (fun i => (bounds i).2.2.2.2.2.2)
  refine ⟨W,?_,hcover,hcl,hcr⟩
  intro i
  have hpos : 0 < (W i).card := (hW i).1.symm ▸ (bounds i).2.2.2.2.1.pos
  exact ⟨(hW i).1,(hW i).2.1,(hW i).2.2.1,
    projected_layer_certificate G J diag e f (left i) (right i) (W i) hpos
      (g/2) (β/2) (2*τ) a 2 (hW i).2.2.2⟩

end
end DenseVTSpanning
