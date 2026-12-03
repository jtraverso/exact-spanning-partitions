module

public import SL_OrdinaryVisitSamples
public import SL_OrdinaryVisitLoss
public import SL_OrdinaryVisitSampleAssembly
public import SL_CyclesToPaths

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- For the ordinary branch of the strong invariant partition, the anchor sets,
exact samples, terminal pairs and linking paths are all produced from the host
and request. The same partition routes mixed requests at the uniform scale. -/
theorem ordinary_host_routes_at : ∃ C : ℝ, 0 < C ∧
    ∀ {n d k L : ℕ} {G : SimpleGraph (V n)} {P : Partition n} {α ε : ℝ},
      Host α G → Admissible α G P → P.paired = false → StrongCoverCuts G P d →
      α*n ≤ d → 7*(d:ℝ)/8 ≤ k → k ≤ d → 0 < k → (∀ u, CoreDegree G P u = k) →
      0 < α → α ≤ 1 → ε ≤ α^3/8000000000000 → 3 ≤ L →
      C/α^6 ≤ L → C/α^6 ≤ n → RoutesAt ε L G P := by
  obtain ⟨H,hH,sample⟩ := ordinary_visit_samples 1 (by norm_num)
  obtain ⟨B,hB,assemble⟩ := physicalPartition_of_ordinary_visit_samples
  let C := max (max B (1024*H)) 128000000000000
  refine ⟨C,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro n d k L G P α ε host adm hp cuts had h78 kd hk hd ha ha1 heps L3 minL minN
  classical
  have a6 := pow_pos ha 6
  have α6le : α^6 ≤ α^3 := by
    have h3 := (show α^3 ≤ 1 from pow_le_one₀ ha.le ha1)
    nlinarith only [mul_le_mul_of_nonneg_right h3 (pow_nonneg ha.le 3)]
  have bound (M : ℝ) (hm : M ≤ C) : M/α^6 ≤ L :=
    (div_le_div_of_nonneg_right hm a6.le).trans minL
  have base : (128000000000000:ℝ) ≤ C := le_max_right _ _
  have m6 : 10000000/α^6 ≤ (L:ℝ) := bound _ (le_trans (by norm_num) base)
  have weak : ε ≤ α^3/10000000 := by linarith only [heps,pow_nonneg ha.le 3]
  apply (routesAt_iff_all_paths adm ha ha1 L3 weak m6).mpr
  intro F J budget t R hr paths
  have live : ∀ i, R.ends i ≠ none := by
    intro i
    obtain ⟨a,b,eq⟩ := paths i
    simp [eq]
  have ε0 : ε ≤ α^3/2048 := by linarith only [heps,pow_nonneg ha.le 3]
  have L0 : 4096/α^3 ≤ (L:ℝ) := by
    apply (div_le_iff₀ (pow_pos ha 3)).mpr
    nlinarith only [(div_le_iff₀ a6).mp m6,
      mul_le_mul_of_nonneg_left α6le (Nat.cast_nonneg L (α:=ℝ))]
  obtain ⟨z,out,s,order,row,col,share,hz,load,coords,good⟩ :=
    ordinary_located_path_request_quota_visits host adm hp hr budget ha ha1 ε0 L0 live
  let T := componentBlockTerminals z out R
  obtain ⟨_,loc,sep⟩ := component_block_terminals_spec z out hr coords
  let vertex (b : Fin P.r) := Classical.choose (adm.2.2.1 b)
  have block (b) : P.block (vertex b) = b := Classical.choose_spec (adm.2.2.1 b)
  let sheet (b : Fin P.r) := physicalSheet P (vertex b,false) true
  have eqSheet (b : Fin P.r) : sheet b = Finset.univ.filter (fun u => P.block u=b) := by
    ext u
    simp [sheet,physicalSheet,SameLift,hp,block] <;> exact eq_comm
  let free (b : Fin P.r) := sheet b \ (F ∪ Finset.univ.biUnion (fun i => T i b))
  let x (b : Fin P.r) := (k:ℝ)/(sheet b).card
  let δ (b : Fin P.r) := (k:ℝ)/(2*(free b).card)
  have hrNat : 1 ≤ P.r := adm.1
  have hr1 : (1:ℝ) ≤ P.r := by exact_mod_cast hrNat
  have xbounds (b) : 7*α*P.r/8 ≤ x b ∧ x b ≤ 1 := by
    have hkm : k ≤ (sheet b).card := (physical_sheet_core_rectangles cuts kd hk hd (vertex b,false)).1
    have hm : (0:ℝ) < (sheet b).card := Nat.cast_pos.mpr (hk.trans_le hkm)
    have hsize : (P.r:ℝ)*(sheet b).card ≤ n := by
      exact_mod_cast (physical_sheet_size_bounds P host adm hk hd (vertex b,false)).1
    exact ⟨(le_div_iff₀ hm).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hsize ha.le,had,h78]),
      (div_le_one hm).mpr (Nat.cast_le.mpr hkm)⟩
  letI : Nonempty (Fin t) := ⟨⟨0,hr.1⟩⟩
  have supply (b : Fin P.r) : ∃ S : Fin t → Finset (V n),
      x b/2 ≤ δ b ∧ δ b ≤ x b ∧ (∀ i, S i ⊆ free b) ∧
      (∀ u ∈ free b, ∃! i, u ∈ S i) ∧ ∀ i, (S i).card = s i b ∧
        TwoSidedRectangle (survivingRectangleRelation G.Adj J.Adj (fun _ => none)) (S i) (S i)
          (narrowSampleGain (x b)) (narrowSampleMass (x b)) (narrowSampleWindow (x b)) ∧
        ∀ u ∈ S i ∪ T i b, neighborCountRange (S i)
          (survivingRectangleRelation G.Adj J.Adj (fun _ => none) u) (δ b) 2 := by
    have location (i : Fin t) : T i b ⊆ sheet b \ F := by
      intro u hu
      have member : u ∈ sheet b := by
        rw [eqSheet]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(loc i b u hu).1⟩
      exact Finset.mem_sdiff.mpr ⟨member,(loc i b u hu).2⟩
    have sumOrder := hr.2.2.1
    have small := ordinary_visit_free_pool_loss (fun i => T i b) R.order host adm ha ha1
      (show (0:ℝ) < 1000000000000 by norm_num) had h78 hk hd budget (by norm_num at heps ⊢; exact heps)
      hr.2.1 (by omega) (fun i => load i b) (by norm_num; exact bound _ base)
      (by norm_num; exact (div_le_div_of_nonneg_right base a6.le).trans minN) (vertex b,false)
    have count (i) : ((T i b).card:ℝ) ≤ 1*s i b := by
      have hx : α*(P.r:ℝ)/2 ≤ x b := by
        nlinarith only [(xbounds b).1,mul_nonneg ha.le (Nat.cast_nonneg P.r (α:=ℝ))]
      have hload : ((T i b).card:ℝ) ≤ 6*(P.r:ℝ)+2 := by exact_mod_cast load i b
      have paid := ordinary_visit_load_at_scale ha ha1 hr1 (show (0:ℝ) ≤ 1 by norm_num)
        (Nat.cast_nonneg (R.order i)) (Nat.cast_nonneg (s i b)) hx (share i b) hload
        ((bound _ (by dsimp [C]; exact (by norm_num : (512:ℝ)*1 ≤ 128000000000000).trans base)).trans
          (Nat.cast_le.mpr (hr.2.1 i)))
      have xnon : 0 ≤ x b := by dsimp [x]; positivity
      have x2 : (x b)^2 ≤ 1 := pow_le_one₀ xnon (xbounds b).2
      nlinarith only [paid,mul_le_mul_of_nonneg_right x2 (Nat.cast_nonneg (s i b) (α:=ℝ))]
    have minH : 1024*H/α^6 ≤ (L:ℝ) := bound _ ((le_max_right B _).trans (le_max_left _ _))
    have req (i) : H/(x b)^6 ≤ s i b := by
      apply PermutationSampling.component_pays_sample_threshold ha hr1 hH.le (xbounds b).1 _ (share i b)
      apply le_trans _ (minH.trans (Nat.cast_le.mpr (hr.2.1 i)))
      rw [show (7*α/8)^6 = (7/8:ℝ)^6*α^6 by ring,← div_div]
      apply div_le_div_of_nonneg_right _ a6.le
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < (7/8:ℝ)^6)).mpr
      norm_num <;> linarith only [hH.le]
    have marginal : (∑ i, s i b) + (∑ i, (T i b).card) + (F ∩ sheet b).card = (sheet b).card := by
      have fi : F ∩ sheet b = F.filter (fun u => P.block u = b) := by ext u; simp [eqSheet]
      rw [fi,eqSheet]
      exact col b
    have space := ordinary_visit_free_pool_card (sheet b) F (fun i => T i b) (fun i => s i b)
      location (fun i j hij => sep i j hij b b) marginal
    obtain ⟨low,high,S,ss,un,data⟩ := sample cuts kd hk hd budget hp (vertex b,false)
      (fun i => T i b) (fun i => s i b) location count req space small.2.2
    exact ⟨S,low,high,ss,un,data⟩
  choose S lo hi sub unique data using supply
  apply assemble host adm hp hr (by omega) ha ha1 (bound _ ((le_max_left B _).trans (le_max_left _ _)))
    z out hz coords (fun j => (good j).1) order (fun i b => S b i) x δ
  · intro i b v h
    have hv := (Finset.mem_sdiff.mp (sub b i h)).1
    rw [eqSheet] at hv
    exact (Finset.mem_filter.mp hv).2
  · intro i j ne b
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨a,_,own⟩ := unique b v (sub b i hv)
    exact ne ((own i hv).trans (own j hw).symm)
  · intro i j b
    exact Finset.disjoint_left.mpr (fun v hv ht => (Finset.mem_sdiff.mp (sub b i hv)).2
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ht⟩)))
  · intro i b
    exact Finset.disjoint_left.mpr (fun v hv hf => (Finset.mem_sdiff.mp (sub b i hv)).2
      (Finset.mem_union_left _ hf))
  · intro i
    rw [show (∑ b, (S b i).card) = ∑ b, s i b from Finset.sum_congr rfl (fun b _ => (data b i).1)]
    exact row i
  · intro i b
    rw [(data b i).1]; exact share i b
  · intro b
    exact ⟨by nlinarith only [(xbounds b).1,mul_nonneg ha.le (Nat.cast_nonneg P.r (α:=ℝ))],
      (xbounds b).2,lo b,hi b⟩
  · exact fun i b => (data b i).2.1
  · exact fun i b => (data b i).2.2

end
end DenseVTSpanning
