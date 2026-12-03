module

public import SL_PhysicalGoodLayers
public import SL_ProjectedLayerCertificate
public import SL_GlobalLayerSampling
public import SL_NarrowSheetWindow

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
open PermutationSampling
noncomputable section

/-- The surviving subpool admits a simultaneous partition with the narrow
window required for local spanning linkage. The physical projections have
the prescribed unequal orders and retain the sixth-power size threshold. -/
theorem narrow_sixth_power_physical_layers (C : ℝ) (hC : 0 ≤ C) :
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
      let g := coreRectangleGain k m / 32768
      let β := coreRectangleMass k m / 32768
      let τ := coreRectangleWindow k m / 32768
      let c := ε*n-((F.card+extra:ℕ):ℝ)
      let a := (k:ℝ)/(2*Fintype.card I)
      let R := survivingRectangleRelation G.Adj J.Adj diag
      Finset.univ.map e ⊆ A → Finset.univ.map f ⊆ B →
      Disjoint (Finset.univ.map e) F → Disjoint (Finset.univ.map f) F →
      (1-g/4)*m ≤ Fintype.card I →
      2*(((m-Fintype.card I : ℕ):ℝ)+c+1) ≤ k →
      (c+1)*m ≤ β*m^2/2 →
      ∀ (Z : T → Type*) [∀ i, Fintype (Z i)] (left right : ∀ i, Z i → V n) (sizes : T → ℕ),
      (∀ i z, left i z ∈ A \ F) → (∀ i z, right i z ∈ B \ F) →
      (∀ i, (Fintype.card (Z i) : ℝ) ≤ C*sizes i) →
      (∀ i, H/t^6 ≤ sizes i) → ∑ i, sizes i = Fintype.card I →
      t/2 ≤ a ∧ a ≤ t ∧ 4096*(2*(2*τ)) ≤ a/2 ∧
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
    sixth_power_layer_threshold (1/(5120*32768)) (1/(10240*32768)) (1/2) C (by norm_num) (by norm_num) (by norm_num) hC
  refine ⟨H,hH,?_⟩
  intro n d k G J P F extra ε hcut hkd hk hdeg hbudget x I T _ _ _ _ _ e f diag hdiag
    A B m t g β τ c a R he hf hFL hFR hkeep hroom hfault Z _ left right sizes hL hR hA hs htotal
  have hkm := (physical_sheet_core_rectangles hcut hkd hk hdeg x).1
  have hrect := narrow_physical_sheet_rectangles hcut hkd hk hdeg x
  change k ≤ m at hkm
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (hk.trans_le hkm)
  have ht : 0 < t := div_pos (Nat.cast_pos.mpr hk) hm
  have ht1 : t ≤ 1 := (div_le_one hm).mpr (Nat.cast_le.mpr hkm)
  have hbal : A.card = m := physical_sheet_card_eq P hk hdeg x
  have hw : coreRectangleWindow k m = t/16 := by dsimp only [t,coreRectangleWindow]; ring
  have hgg : (1/(5120*32768))*t ≤ g/2 := by
    change _ ≤ ((coreRectangleWindow k m/160)/32768)/2
    rw [hw]
    apply le_of_eq
    ring
  have hbb : (1/(10240*32768))*t^2 ≤ β/2 := by
    change _ ≤ ((coreRectangleWindow k m)^2/20/32768)/2
    rw [hw]
    apply le_of_eq
    ring
  have hI : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : Fintype.card I ≤ m := by simpa only [Finset.card_map,Finset.card_univ] using Finset.card_le_card hf
  have haa : (1/2)*t ≤ a := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*Fintype.card I)).mpr
    have htm : t*m = (k:ℝ) := div_mul_cancel₀ _ hm.ne'
    linarith only [htm,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub : (Fintype.card I:ℝ) ≤ m) ht.le]
  have top : a ≤ t := by
    change (k:ℝ)/(2*Fintype.card I) ≤ t
    apply (div_le_iff₀ (by positivity)).mpr
    have g1 : g ≤ 1 := by change (coreRectangleWindow k m/160)/32768 ≤ 1; rw [hw]; linarith only [ht1]
    have half : (m:ℝ) ≤ 2*Fintype.card I := by
      nlinarith only [hkeep,mul_le_mul_of_nonneg_right g1 hm.le,hm.le]
    have eq : t*(m:ℝ) = k := div_mul_cancel₀ _ hm.ne'
    nlinarith only [eq,mul_le_mul_of_nonneg_left half ht.le]
  have bounds (i : T) :=
    hthreshold t (g/2) (β/2) a (sizes i) (Fintype.card (Z i)) ht ht1 hgg hbb haa (hs i) (hA i)
  have any := bounds (Classical.choice (inferInstance : Nonempty T))
  obtain ⟨hβ,hβg,hgτ,hτ,_⟩ := core_rectangle_parameter_bounds hk hkm
  obtain ⟨W,hW,hcover,hcl,hcr⟩ := physical_good_layers_of_core G J P x F extra k ε hbudget hk hdeg
    diag hdiag e f he hf hFL hFR Z left right hL hR hroom g β τ (by dsimp only [β]; positivity)
    (by dsimp only [β,g]; linarith only [hβg]) (by dsimp only [g,τ]; linarith only [hgτ])
    (by dsimp only [τ]; linarith only [hτ])
    hrect (by rw [hbal]; exact hkeep) (by rw [hbal]; exact hfault) sizes htotal _
    any.1 any.2.1 (fun i => (bounds i).2.2.2.2.1) _ any.2.2.1 any.2.2.2.1
    (fun i => (bounds i).2.2.2.2.2.1) (fun i => (bounds i).2.2.2.2.2.2)
  refine ⟨by linarith only [haa],top,sampled_sheet_linkage_window k m (Fintype.card I) Fintype.card_pos hsub,W,?_,hcover,hcl,hcr⟩
  intro i
  have hpos : 0 < (W i).card := (hW i).1.symm ▸ (bounds i).2.2.2.2.1.pos
  exact ⟨(hW i).1,(hW i).2.1,(hW i).2.2.1,
    projected_layer_certificate G J diag e f (left i) (right i) (W i) hpos
      (g/2) (β/2) (2*τ) a 2 (hW i).2.2.2⟩

end
end DenseVTSpanning
