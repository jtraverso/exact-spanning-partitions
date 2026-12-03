module

public import SL_PairedBlockData
public import SL_PairedVisitSamples
public import SL_PairedVisitMatching
public import SL_PairedVisitReservations
public import SL_PairedHostVisitBounds
public import SL_VisitSubpoolRoom
public import SL_CyclesToPaths
public import SL_StrongPairedReduction

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 580000 in
/-- The physical paired strong-partition router at the uniform cubic and
sixth-power scales. The same selected connectors, quota table, matching,
and allocation underlie all cells of the routed request. -/
theorem paired_host_routes_at : ∃ C : ℝ, 0 < C ∧
    ∀ {n d k L : ℕ} {G : SimpleGraph (V n)} {P : Partition n} {α ε : ℝ},
      Host α G → Admissible α G P → P.paired = true → StrongCoverCuts G P d →
      α*n ≤ d → 7*(d:ℝ)/8 ≤ k → k ≤ d → 0 < k → (∀ u, CoreDegree G P u = k) →
      0 < α → α ≤ 1/2 → ε ≤ α^3/10^30 → 3 ≤ L →
      C/α^6 ≤ L → C/α^6 ≤ n → RoutesAt ε L G P := by
  obtain ⟨H,hH,sample⟩ := paired_visit_samples 1 (by norm_num)
  obtain ⟨B,hB,assemble⟩ := physicalPartition_of_paired_block_data
  let M := max H B
  let C := max (1024*M) (10^30)
  refine ⟨C,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro n d k L G P α ε host adm hp cuts had h78 kd hk hd ha ha2 heps L3 minL minN
  classical
  have ha1 : α ≤ 1 := by linarith only [ha2]
  have a6 := pow_pos ha 6
  have limit : (10:ℝ)^30 ≤ C := le_max_right _ _
  have lpay := (div_le_div_of_nonneg_right limit a6.le).trans minL
  have npay := (div_le_div_of_nonneg_right limit a6.le).trans minN
  have base : 10000000/α^6 ≤ (L:ℝ) := (div_le_div_of_nonneg_right (by norm_num) a6.le).trans lpay
  have eu : ε ≤ α^3/10000000 := by linarith only [heps,pow_nonneg ha.le 3]
  apply (routesAt_iff_all_paths adm ha ha1 L3 eu base).mpr
  intro F J budget t R hr paths
  haveI : Nonempty (Fin t) := ⟨⟨0,hr.1⟩⟩
  have live (i) : R.ends i ≠ none := by obtain ⟨a,b,e⟩ := paths i; simp [e]
  obtain ⟨h,z,out,m0,s,res,loads,tours,_,pos,flow,coord,good,fd,owner,row,share,_,_,leftover,_,reserve⟩ :=
    paired_visit_physical_reservations host adm hp hr budget ha ha1 eu base live
  apply assemble host adm hp hr (by omega) h z out s res pos flow coord (fun j => (good j).1)
    tours row
  intro b
  let term := componentBlockTerminals z out R
  let layer (i : Fin t) := Finset.univ.biUnion (term i)
  let D := Finset.univ.biUnion layer
  obtain ⟨u,hu⟩ := adm.2.2.1 b
  let v : V n × Bool := (u,P.side u)
  let back : V n × Bool := (u,!P.side u)
  let A0 := physicalSheet P back false
  let B0 := physicalSheet P back true
  let m := (physicalSheet P v true).card
  let x := (k:ℝ)/m
  let c := ε*n-(F.card:ℝ)
  have aligned (a : Bool) : physicalSheet P v a =
      Finset.univ.filter (fun w => P.block w = b ∧ P.side w = a) :=
    paired_visit_aligned_sheets P hp u b hu a
  have swapped (a : Bool) : physicalSheet P back a = physicalSheet P v (!a) :=
    (paired_visit_oriented_sheets P hp u b hu a).trans (aligned (!a)).symm
  have size : B0.card = m := by
    change (physicalSheet P back true).card = (physicalSheet P v true).card
    rw [swapped]
    exact physical_sheet_card_eq P hk hd v
  obtain ⟨density,cz,whole,pay⟩ := paired_host_visit_bounds host adm hr budget ha ha1 heps
    lpay npay had h78 hk hd h z out loads s res share leftover v b
  change 7*α*P.r/8 ≤ x at density
  have toCharge : 2*(∑ i, ((term i b).card:ℝ))+2*F.card+((t:ℝ)+4*F.card+2)+c+1 ≤
      ((k:ℝ)/B0.card)^2*B0.card/10^12 := by rw [size]; exact whole
  obtain ⟨_,_,_,alignedT,μ,leq,req,edges,splitLoss⟩ := paired_visit_protected_matching hr hp cuts kd hk hd budget
    h z out loads coord u b hu toCharge
  let e := sheetInclusion A0
  let f := matchedProjection μ
  have protect (a) : ¬ (e a ∈ F ∪ D ∧ f a ∈ F ∪ D) := (edges a).2.2
  obtain ⟨Q,Qsub,Qcard,Qsum,⟨Ep⟩,⟨Em⟩⟩ := reserve b (↥A0) e f leq req protect
  let U := freePairPool e f (F ∪ D) \ Q
  have miss : ((m-U.card:ℕ):ℝ)+c+1 ≤ x^2*m/10^12 := by
    have cost := splitLoss Q Qsub Qcard
    change ((B0.card-U.card:ℕ):ℝ)+c+1 ≤ ((k:ℝ)/B0.card)^2*B0.card/10^12 at cost
    rwa [size] at cost
  have km : k ≤ m := (physical_sheet_core_rectangles cuts kd hk hd v).1
  have Um : U.card ≤ m := by
    have h := Finset.card_le_univ U
    simpa only [Fintype.card_coe,show A0.card = m from congrArg Finset.card alignedT.symm] using h
  obtain ⟨upos,keep,room,mass⟩ := narrow_visit_subpool_room hk km Um cz miss
  have fx : Finset.univ.map f = physicalSheet P v false := req.trans (aligned false).symm
  have ex : Finset.univ.map e = physicalSheet P v true := leq.trans (aligned true).symm
  have loc (w) : P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧ out w ∉ F ∪ (Terminals R).toFinset :=
    ⟨congrArg Prod.fst (coord w).1,(coord w).2⟩
  have small (i) : (matchedTerminalPairs e f (layer i)).card = (term i b).card := by
    refine (component_matched_terminal_groups z out hr loc).2.2 b _ e f ?_ ?_ protect i
    · rw [leq,req]
      exact Finset.disjoint_left.mpr fun w hw hv =>
        Bool.noConfusion (((Finset.mem_filter.mp hw).2.2).symm.trans (Finset.mem_filter.mp hv).2.2)
    · rw [leq,req]
      ext w
      cases hside : P.side w <;> simp [hside]
  let norm (i : Fin t) := ∑ j, (|h i j|:ℝ)
  have tag (i) : (((h i b).toNat:ℝ)+((-h i b).toNat:ℝ)) ≤ norm i := by
    have sum := Finset.single_le_sum (fun a _ => abs_nonneg (h i a)) (Finset.mem_univ b)
    have hnat : ((h i b).toNat:ℤ)+((-h i b).toNat:ℤ) = |h i b| := by
      rcases le_total 0 (h i b) with hz|hz
      · rw [abs_of_nonneg hz]; omega
      · rw [abs_of_nonpos hz]; omega
    dsimp only [norm]
    exact_mod_cast hnat.trans_le sum
  have xp : 0 < x := div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (hk.trans_le km))
  have x1 : x ≤ 1 := (div_le_one (Nat.cast_pos.mpr (hk.trans_le km))).mpr (Nat.cast_le.mpr km)
  have g1 : (narrowSampleGain x/2)^2/128 ≤ 1 := by
    have hg : narrowSampleGain x/2 ≤ 1 := by dsimp [narrowSampleGain]; linarith only [x1]
    have hg0 : 0 ≤ narrowSampleGain x/2 := by unfold narrowSampleGain; positivity
    have sq : (narrowSampleGain x/2)^2 ≤ 1 := pow_le_one₀ hg0 hg
    linarith only [sq]
  have load (i) : (2*(matchedTerminalPairs e f (layer i)).card:ℝ)+(h i b).toNat+
      (-h i b).toNat+2*(res i b:ℝ) ≤ 1*s i b := by
    rw [small]
    have charge := (pay i).1
    change 2*(((term i b).card:ℝ)+res i b)+norm i ≤ (narrowSampleGain x/2)^2*(s i b)/128 at charge
    linarith only [charge,tag i,mul_le_mul_of_nonneg_right g1 (Nat.cast_nonneg (s i b) (α:=ℝ))]
  have hr1 : (1:ℝ) ≤ P.r := by exact_mod_cast adm.1
  have Hscale (i) : M/x^6 ≤ (s i b:ℝ) := by
    apply PermutationSampling.component_pays_sample_threshold ha hr1 (hH.trans_le (le_max_left _ _)).le
      density _ (share i b)
    have low := (div_le_div_of_nonneg_right (le_max_left (1024*M) (10^30:ℝ)) a6.le).trans minL
    apply le_trans _ (low.trans (Nat.cast_le.mpr (hr.2.1 i)))
    rw [show (7*α/8)^6 = (7/8:ℝ)^6*α^6 by ring,← div_div]
    apply div_le_div_of_nonneg_right _ a6.le
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < (7/8:ℝ)^6)).mpr
    have Mp : 0 < M := hH.trans_le (le_max_left _ _)
    norm_num <;> linarith only [Mp.le]
  have enough (i : Fin t) : H/x^6 ≤ (s i b:ℝ) :=
    (div_le_div_of_nonneg_right (le_max_left H B) (pow_nonneg xp.le 6)).trans (Hscale i)
  have sampler := sample (I := ↥A0) (K := Fin t) (extra := 0) cuts kd hk hd budget v e f D layer Q
    (fun i => (h i b).toNat) (fun i => (-h i b).toNat) (fun i => res i b) (fun i => s i b)
  obtain ⟨lo,hi,A,Bs,S,Ts,left,right,data⟩ := sampler fx ex fd protect Qsub owner Ep Em
    (Finset.card_pos.mp upos) load enough Qsum.symm keep room mass
  have layerMem (i : Fin t) : term i b ⊆ layer i :=
    fun _ hw => Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hw⟩
  have allMem (i : Fin t) : layer i ⊆ D :=
    fun _ hw => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hw⟩
  have leftCard (i) : (A i).card = s i b + (term i b).card + res i b + (-h i b).toNat := by
    calc
      _ = (matchedTerminalPairs e f (layer i)).card + (-h i b).toNat + res i b + s i b :=
        (data i).1
      _ = _ := by rw [small i]; ac_rfl
  have rightCard (i) : (Bs i).card = s i b + (term i b).card + res i b + (h i b).toNat := by
    calc
      _ = (matchedTerminalPairs e f (layer i)).card + (h i b).toNat + res i b + s i b :=
        (data i).2.1
      _ = _ := by rw [small i]; ac_rfl
  refine ⟨{ A := A, B := Bs, S := S, T := Ts, x := x, δ := (k:ℝ)/(2*U.card)
            leftPart := ?_, rightPart := ?_, leftCard := leftCard, rightCard := rightCard
            sampleCard := fun i => (data i).2.2.1
            terminals := ?_, fresh := ?_
            contain := fun i => ⟨(data i).2.2.2.2.1,(data i).2.2.2.2.2.1⟩
            scale := ⟨xp,x1,lo,hi⟩, linkSize := ?_, anchorSize := ?_
            rectangle := fun i => (data i).2.2.2.2.2.2.2.2.2.1
            leftDegrees := fun i => (data i).2.2.2.2.2.2.2.2.2.2.1
            rightDegrees := fun i => (data i).2.2.2.2.2.2.2.2.2.2.2
            visitSize := ?_ }⟩
  · rw [←aligned false]; exact left
  · rw [←aligned true]; exact right
  · intro i w hw
    have wb := ((component_block_terminals_spec z out hr loc).2.1 i b w hw).1
    cases side : P.side w with
    | false =>
      apply Finset.mem_union_left
      apply (data i).2.2.2.2.2.2.2.1
      exact Finset.mem_inter.mpr ⟨layerMem i hw,(aligned false).symm ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,wb,side⟩⟩
    | true =>
      apply Finset.mem_union_right
      apply (data i).2.2.2.2.2.2.2.2.1
      exact Finset.mem_inter.mpr ⟨layerMem i hw,(aligned true).symm ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,wb,side⟩⟩
  · intro i
    exact Disjoint.mono_left ((layerMem i).trans (allMem i)) (data i).2.2.2.2.2.2.1
  · intro i
    have hs := (div_le_iff₀ (pow_pos xp 6)).mp (Hscale i)
    exact (le_max_right H B).trans (hs.trans_eq (mul_comm _ _))
  · intro i
    rw [leftCard]
    push_cast
    have charge := (pay i).2
    change (s i b:ℝ)+(2*(((term i b).card:ℝ)+res i b)+norm i) ≤ (1+narrowSampleGain x/8)*s i b at charge
    linarith only [charge,tag i,Nat.cast_nonneg ((term i b).card) (α:=ℝ),
      Nat.cast_nonneg (res i b) (α:=ℝ),Nat.cast_nonneg ((h i b).toNat) (α:=ℝ)]
  · intro i
    have charge := (pay i).1
    change 2*(((term i b).card:ℝ)+res i b)+norm i ≤ (narrowSampleGain x/2)^2*(s i b)/128 at charge
    have zero : 0 ≤ norm i := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith only [charge,zero,Nat.cast_nonneg ((term i b).card) (α:=ℝ),
      Nat.cast_nonneg (res i b) (α:=ℝ)]

/-- The three upper statements follow at their frozen quantifiers. -/
theorem slA13_upper_targets : E12d ∧ E17 ∧ E18Upper := by
  obtain ⟨C,hC,route⟩ := paired_host_routes_at
  apply upper_targets_of_paired_strong_routing (B := C) (c := 1/(10:ℝ)^30) hC (by norm_num)
  intro n d k L G P α ε host adm hp cuts had h78 kd hk hd ha ha2 he L3 minL minN
  apply route host adm hp cuts had h78 kd hk hd ha ha2 _ L3 minL minN
  linarith only [he]

theorem e12d_proof : E12d := slA13_upper_targets.1

theorem e17_proof : E17 := slA13_upper_targets.2.1

theorem e18Upper_proof : E18Upper := slA13_upper_targets.2.2

end
end DenseVTSpanning
