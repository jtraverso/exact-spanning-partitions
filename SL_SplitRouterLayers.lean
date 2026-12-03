module

public import SL_SplitMatchingOrders
public import SL_RouterSheetSampling
public import SL_PhysicalLossBudget

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
open PermutationSampling
noncomputable section

/-- Choose the matching on the two physical sheets using only the counts of
protected vertices actually in those sheets. No protected vertex on one
side receives a protected mate on the other side. -/
theorem protected_matching_at_router_budget {n d k : ℕ} {G J : SimpleGraph (V n)}
    {P : Partition n} {F D : Finset (V n)} {extra : ℕ} {ε : ℝ}
    (hcut : StrongCoverCuts G P d) (hkd : k ≤ d) (hk : 0 < k)
    (hdeg : ∀ u, CoreDegree G P u = k) (hbudget : Budget ε P G F J extra)
    (x : V n × Bool) (q : ℕ) :
    let A := physicalSheet P x false
    let B := physicalSheet P x true
    let p := (A ∩ (F ∪ D)).card + (B ∩ (F ∪ D)).card
    let c := ε*n-((F.card+extra:ℕ):ℝ)
    let t := (k:ℝ)/B.card
    ((p+q:ℕ):ℝ)+c+1 ≤ t^2*B.card/100000000 →
    ∃ μ : ↥A ≃ ↥B, ∀ i : ↥A, G.Adj i.val (μ i).val ∧ ¬ J.Adj i.val (μ i).val ∧
      ¬ (i.val ∈ F ∪ D ∧ (μ i).val ∈ F ∪ D) := by
  intro A B p c t hbudget'
  let L := A ∩ (F ∪ D)
  let R := B ∩ (F ∪ D)
  have hkm := (physical_sheet_core_rectangles hcut hkd hk hdeg x).1
  change k ≤ B.card at hkm
  obtain ⟨j,_,hj⟩ := budget_internal_degree_witness hbudget
  have hc : 0 ≤ c := by dsimp only [c]; push_cast at hj ⊢; linarith only [hj,Nat.cast_nonneg j (α := ℝ)]
  have cost : (p:ℝ)+c+1 ≤ ((k:ℝ)/B.card)^2*B.card/100000 := by
    change _ ≤ t^2*B.card/100000
    push_cast at hbudget'
    linarith only [hbudget',Nat.cast_nonneg q (α := ℝ),
      mul_nonneg (sq_nonneg t) (Nat.cast_nonneg B.card : (0:ℝ) ≤ B.card)]
  obtain ⟨_,_,mass,room,prod,_⟩ := physical_loss_budget hk hkm (p:ℝ) c (Nat.cast_nonneg _) hc cost
  have hl : L.card ≤ p := Nat.le_add_right _ _
  have hr : R.card ≤ p := Nat.le_add_left _ _
  have maxcap : ((max L.card R.card : ℕ):ℝ) ≤ (p:ℝ) := Nat.cast_le.mpr (max_le hl hr)
  have product : (L.card:ℝ)*R.card ≤ (p:ℝ)^2 := by
    rw [pow_two]; exact mul_le_mul (Nat.cast_le.mpr hl) (Nat.cast_le.mpr hr) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨μ,hμ⟩ := physical_sheet_protected_matching hcut hkd hk hdeg hbudget x L R mass
    (by change _ ≤ (k:ℝ); linarith only [room,maxcap]) (product.trans_lt prod)
  refine ⟨μ,fun i => ⟨(hμ i).1,(hμ i).2.1,?_⟩⟩
  rintro ⟨hi,hj⟩
  exact (hμ i).2.2 ⟨Finset.mem_inter.mpr ⟨i.property,hi⟩,Finset.mem_inter.mpr ⟨(μ i).property,hj⟩⟩

/-- Split the prescribed number of intact pairs and sample the remainder
at the routing window, retaining the matching edges and the exact group
sizes in the physical graph. -/
theorem split_router_sheet_layers (C : ℝ) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧ ∀ {n d k : ℕ} {G J : SimpleGraph (V n)} {P : Partition n}
      {F D : Finset (V n)} {extra : ℕ} {ε : ℝ},
      StrongCoverCuts G P d → k ≤ d → 0 < k → (∀ u, CoreDegree G P u = k) →
      Budget ε P G F J extra → ∀ (x : V n × Bool) (q : ℕ),
      let A := physicalSheet P x false
      let B := physicalSheet P x true
      let p := (A ∩ (F ∪ D)).card+(B ∩ (F ∪ D)).card
      let t := (k:ℝ)/B.card
      let τ := t/131072
      let c := ε*n-((F.card+extra:ℕ):ℝ)
      ((p+q:ℕ):ℝ)+c+1 ≤ t^2*B.card/100000000 →
      ∀ {T : Type*} [Fintype T] [Nonempty T] (sizes : T → ℕ),
      (∑ i, sizes i)+q+p = B.card → (∀ i, H/t^6 ≤ sizes i) →
      ∃ (μ : ↥A ≃ ↥B) (Q : Finset ↥A),
        let e := sheetInclusion A
        let f := matchedProjection μ
        let S := freePairPool e f (F ∪ D)
        let Z := S \ Q
        let l := restrictedPoolEmbedding e Z
        let r := restrictedPoolEmbedding f Z
        let rel := survivingRectangleRelation G.Adj J.Adj (matchingDiagonal e f)
        let a := (k:ℝ)/(2*Fintype.card ↥Z)
        Q ⊆ S ∧ Q.card = q ∧ Q ∪ Z = S ∧ Fintype.card ↥Z = ∑ i, sizes i ∧
        (∀ i ∈ S, GoodEdge G J F (e i) (f i) ∧ e i ∉ D ∧ f i ∉ D) ∧
        ∀ (K : T → Type*) [∀ i, Fintype (K i)] (left right : ∀ i, K i → V n),
          (∀ i z, left i z ∈ A \ F) → (∀ i z, right i z ∈ B \ F) →
          (∀ i, (Fintype.card (K i):ℝ) ≤ C*sizes i) →
          4096*(2*(2*τ)) ≤ a/2 ∧
          ∃ W : T → Finset ↥Z,
            (∀ i, (W i).card = sizes i ∧
              TwoSidedRectangle rel ((W i).map l) ((W i).map r)
                (((τ/160)/2)/2) (((t*τ/320)/2)/64) (2*(2*τ)) ∧
              (∀ u, u ∈ (W i).map l ∨ u ∈ Set.range (left i) →
                neighborCountRange ((W i).map r) (rel u) a 2) ∧
              (∀ v, v ∈ (W i).map r ∨ v ∈ Set.range (right i) →
                neighborCountRange ((W i).map l) (fun u => rel u v) a 2)) ∧
            (∀ z, ∃! i, z ∈ W i) ∧
            (∀ u ∈ Finset.univ.map l, ∃! i, u ∈ (W i).map l) ∧
            (∀ v ∈ Finset.univ.map r, ∃! i, v ∈ (W i).map r) := by
  obtain ⟨H,hH,router⟩ := sixth_power_router_sheet_layers C hC
  refine ⟨H,hH,?_⟩
  intro n d k G J P F D extra ε hcut hkd hk hdeg hbudget x q A B p t τ c hloss T _ _ sizes hcount hsizes
  obtain ⟨μ,hμ⟩ := protected_matching_at_router_budget hcut hkd hk hdeg hbudget x q (D := D) hloss
  let e := sheetInclusion A
  let f := matchedProjection μ
  obtain ⟨he,hf⟩ := matching_projections_cover μ
  obtain ⟨Q,hQ,hq,_,uni,hN,hgood,hl,hr,hFL,hFR,cost⟩ :=
    split_protected_matching_indices G J P x F D e f (∑ i, sizes i) q k c he hf hμ hcount hloss
  let S := freePairPool e f (F ∪ D)
  let Z := S \ Q
  have good (i : ↥A) (hi : i ∈ S) := hgood i (uni.symm ▸ hi)
  have hm : (0:ℝ) < B.card := Nat.cast_pos.mpr (hk.trans_le (physical_sheet_core_rectangles hcut hkd hk hdeg x).1)
  have ht : 0 < t := div_pos (Nat.cast_pos.mpr hk) hm
  let i₀ : T := Classical.choice inferInstance
  have hi : 0 < sizes i₀ := Nat.cast_pos.mp ((div_pos hH (pow_pos ht _)).trans_le (hsizes i₀))
  have hsum : 0 < ∑ i, sizes i := hi.trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le (sizes i)) (Finset.mem_univ i₀))
  have hZ : 0 < Fintype.card ↥Z := by rw [hN]; exact hsum
  letI : Nonempty ↥Z := Fintype.card_pos_iff.mp hZ
  refine ⟨μ,Q,hQ,hq,uni,hN,good,?_⟩
  intro K _ left right hL hR hA
  obtain ⟨hgap,W,hW,hcover,hcl,hcr⟩ := router hcut hkd hk hdeg hbudget x
    (restrictedPoolEmbedding e Z) (restrictedPoolEmbedding f Z) (matchingDiagonal e f)
    (matchingDiagonal_injective e f) hl hr hFL hFR cost K left right sizes hL hR hA hsizes hN.symm
  exact ⟨hgap,W,fun i => ⟨(hW i).1,(hW i).2.2.2⟩,hcover,hcl,hcr⟩

end
end DenseVTSpanning
