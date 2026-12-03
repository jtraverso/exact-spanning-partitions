module

public import SL_PhysicalLayerSource
public import SL_PhysicalSheets
public import SL_SimultaneousLayers

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
open PermutationSampling
noncomputable section

/-- One partition of the indices partitions each projected physical pool,
even when the two physical projections are different. -/
theorem mapped_pool_partition {I H U : Type*} [Fintype I] [DecidableEq U]
    (e : I ↪ U) (W : H → Finset I) (hW : ∀ v, ∃! i, v ∈ W i) :
    ∀ v ∈ Finset.univ.map e, ∃! i, v ∈ (W i).map e := by
  intro v hv
  obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨i,hi,huniq⟩ := hW w
  refine ⟨i, Finset.mem_map.mpr ⟨w,hi,rfl⟩, ?_⟩
  intro j hj
  obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hj
  exact huniq j (e.injective he ▸ hu)

set_option maxHeartbeats 2000000 in
/-- Simultaneous prescribed sizes on a physically indexed free pool. The same
index assignment covers both projected sides, avoids vertex faults and tests
both incidence directions and every predetermined anchor for each group. -/
theorem physical_good_layers_of_core {n : ℕ} {I H : Type*}
    [Fintype I] [LinearOrder I] [Nonempty I] [Fintype H]
    (G J : SimpleGraph (V n)) (P : Partition n) (x : V n × Bool)
    (F : Finset (V n)) (extra k : ℕ) (ε : ℝ) (hbudget : Budget ε P G F J extra)
    (hk : 0 < k) (hdegree : ∀ u, CoreDegree G P u = k)
    (diagonal : V n → Option (V n))
    (hinj : ∀ u v z, z ∈ (diagonal u).toFinset → z ∈ (diagonal v).toFinset → u=v)
    (e f : I ↪ V n) (he : Finset.univ.map e ⊆ physicalSheet P x false)
    (hf : Finset.univ.map f ⊆ physicalSheet P x true)
    (hfreeL : Disjoint (Finset.univ.map e) F) (hfreeR : Disjoint (Finset.univ.map f) F)
    (Z : H → Type*) [∀ i, Fintype (Z i)] (left right : ∀ i, Z i → V n)
    (hleft : ∀ i z, left i z ∈ physicalSheet P x false \ F)
    (hright : ∀ i z, right i z ∈ physicalSheet P x true \ F)
    (hroom : 2*((((physicalSheet P x true).card - Fintype.card I : ℕ) : ℝ)+
      (ε*n-(F.card+extra : ℕ))+1) ≤ k)
    (g β τ : ℝ) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ) (ht : τ ≤ 1/4)
    (hrect : TwoSidedRectangle G.Adj (physicalSheet P x false) (physicalSheet P x true) g β τ)
    (hkeep : (1-g/4)*((physicalSheet P x false).card : ℝ) ≤ Fintype.card I)
    (hfault : (ε*n-(F.card+extra : ℕ)+1)*((physicalSheet P x false).card : ℝ) ≤
      β*((physicalSheet P x false).card : ℝ)^2/2)
    (sizes : H → ℕ) (htotal : ∑ i, sizes i = Fintype.card I)
    (q : ℕ) (hq : 0 < q) (hqcost : 16/(q:ℝ) ≤ (β/2)/16)
    (hsize : ∀ i, JointLayerSize (sizes i) q (g/2) (β/2) ((k:ℝ)/(2*Fintype.card I)))
    (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hlll : ∀ i, (2/κ)*Real.log (8/κ) ≤ (sizes i : ℝ))
    (hprob : ∀ i, jointLayerFailureBound (sizes i) (Fintype.card (Z i)) q (g/2) (β/2)
      ((k:ℝ)/(2*Fintype.card I)) ≤ Real.exp (-(κ*(sizes i : ℝ)))) :
    ∃ W : H → Finset I,
      (∀ i, (W i).card = sizes i ∧
        Disjoint ((W i).map e) F ∧ Disjoint ((W i).map f) F ∧
        JointLayerGood (poolOrientedWeight G J diagonal e f e f)
          (poolOrientedWeight G J diagonal e f (left i) (right i)) (W i)
          (g/2) (β/2) (2*τ) ((k:ℝ)/(2*Fintype.card I)) 2) ∧
      (∀ v, ∃! i, v ∈ W i) ∧
      (∀ u ∈ Finset.univ.map e, ∃! i, u ∈ (W i).map e) ∧
      (∀ v ∈ Finset.univ.map f, ∃! i, v ∈ (W i).map f) := by
  let a := (k:ℝ)/(2*Fintype.card I)
  let M := poolOrientedWeight G J diagonal e f e f
  let anchor i := poolOrientedWeight G J diagonal e f (left i) (right i)
  have hm := physical_sheet_card_eq P hk hdegree x
  have rs := physical_sheet_room P x false f (ε*n-(F.card+extra : ℕ)) k hf hroom
  have ls := physical_sheet_room P x true e (ε*n-(F.card+extra : ℕ)) k he
    (by simpa only [Bool.not_true,hm] using hroom)
  have hg : 0 ≤ g := hb.le.trans hbg
  have hg1 : g ≤ 1 := by linarith
  have hs (i : H) : JointLayerSource M (anchor i) (g/2) (β/2) (2*τ) a 2 :=
    physical_layer_source_of_core G J P F extra k ε hbudget hdegree diagonal hinj
      (physicalSheet P x false) (physicalSheet P x true) e f (left i) (right i) he hf
      (fun z => (Finset.mem_sdiff.mp (hleft i z)).1) (fun z => (Finset.mem_sdiff.mp (hright i z)).1)
      rs ls g β τ hg hg1 hb.le (hg.trans hgt) ht hrect hkeep hfault
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    let v := Classical.choice (inferInstance : Nonempty I)
    have hv := he (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)
    have hdeg := physical_sheet_degrees P hdegree x false (e v) hv
    have hkm : k ≤ (physicalSheet P x true).card := hdeg ▸ Finset.card_filter_le _ _
    have hkR : (k:ℝ) ≤ (physicalSheet P x false).card := by exact_mod_cast hkm.trans_eq hm.symm
    have hnn : (0:ℝ) ≤ (physicalSheet P x false).card := Nat.cast_nonneg _
    have hI : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*Fintype.card I)).mpr
    nlinarith only [hkeep,hkR,mul_nonneg (sub_nonneg.mpr hg1) hnn,hnn]
  obtain ⟨W,hW,hcover⟩ := simultaneous_good_layers Z sizes (fun _ => M) anchor (g/2) (β/2)
    (2*τ) a 2 (by linarith) (by positivity) (by linarith) (by linarith) ha ha1 q hq
    hqcost hs hsize htotal κ hκ hκ1 hlll hprob
  refine ⟨W,?_,hcover,mapped_pool_partition e W hcover,mapped_pool_partition f W hcover⟩
  intro i
  exact ⟨(hW i).1,hfreeL.mono_left (Finset.map_subset_map.mpr (Finset.subset_univ _)),
    hfreeR.mono_left (Finset.map_subset_map.mpr (Finset.subset_univ _)),(hW i).2⟩

end
end DenseVTSpanning
