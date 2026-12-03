module

public import SL_RequestBlockAssembly
public import SL_OrdinaryAnchoredLinkage
public import SL_VisitLoadBudget
public import SL_Budgets

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- On an ordinary host the prescribed physical visits of every component can
be routed simultaneously once the sampler produces the free cells and its
rectangle and degree certificates. All containing layers, terminal embeddings,
pair counts, exact row orders and connector joins are supplied internally. -/
theorem physicalPartition_of_ordinary_visit_samples : ∃ C : ℝ, 0 < C ∧
    ∀ {n t L : ℕ} {G J : SimpleGraph (V n)} {P : Partition n} {F : Finset (V n)}
      {R : Request n t} {α : ℝ}, Host α G → Admissible α G P → P.paired = false →
      Compatible G F L R → 2 ≤ L → 0 < α → α ≤ 1 → C/α^6 ≤ L →
      ∀ (z : Fin t → PhysicalConnectorType G P → ℕ)
        (out : PhysicalConnectorCopies G P z × Bool ↪ V n),
      (∀ i e, 0 < z i e ∧ z i e ≤ 3) →
      (∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) →
      (∀ j, GoodEdge G J F (out (j,false)) (out (j,true))) →
      (∀ i, PhysicalPathVisitOrder R z out i) →
      ∀ (S : Fin t → Fin P.r → Finset (V n)) (x δ : Fin P.r → ℝ),
      let T := componentBlockTerminals z out R
      let rel := survivingRectangleRelation G.Adj J.Adj (fun _ => none)
      (∀ i b v, v ∈ S i b → P.block v = b) →
      (∀ i j, i ≠ j → ∀ b, Disjoint (S i b) (S j b)) →
      (∀ i j b, Disjoint (S i b) (T j b)) →
      (∀ i b, Disjoint (S i b) F) →
      (∀ i, (∑ b, (S i b).card) + (∑ b, (T i b).card) = R.order i) →
      (∀ i b, (R.order i:ℝ)/(16*P.r) ≤ (S i b).card) →
      (∀ b, α*P.r/2 ≤ x b ∧ x b ≤ 1 ∧ x b/2 ≤ δ b ∧ δ b ≤ x b) →
      (∀ i b, TwoSidedRectangle rel (S i b) (S i b) (narrowSampleGain (x b))
        (narrowSampleMass (x b)) (narrowSampleWindow (x b))) →
      (∀ i b u, u ∈ S i b ∪ T i b → neighborCountRange (S i b) (rel u) (δ b) 2) →
      PhysicalPartition G J F R := by
  obtain ⟨H,hH,link⟩ := physical_ordinary_anchored_spanning_linkage
  obtain ⟨B,hB,budgets⟩ := ordinary_visit_anchored_card_budgets
  let C := max B (1024*H)
  refine ⟨C,hB.trans_le (le_max_left _ _),?_⟩
  intro n t L G J P F R α hG hP hp hR hL ha ha1 threshold z out hz hout good orders
    S x δ T rel same apart reserved live row share scale rectangles degrees
  classical
  let visits (i : Fin t) := Classical.choice (choose_path_visit_order (orders i))
  let A (i : Fin t) (b : Fin P.r) := S i b ∪ T i b
  obtain ⟨terminalCard,terminalLive,terminalDis⟩ := component_block_terminals_spec z out hR hout
  have belongs (i b v) (h : v ∈ A i b) : P.block v = b := by
    rcases Finset.mem_union.mp h with hs|ht
    · exact same i b v hs
    · exact (terminalLive i b v ht).1
  have dis (i j : Fin t) (hne : i ≠ j) (b : Fin P.r) : Disjoint (A i b) (A j b) := by
    apply Finset.disjoint_left.mpr
    intro v hi hj
    rcases Finset.mem_union.mp hi with hv|hv <;> rcases Finset.mem_union.mp hj with hw|hw
    · exact Finset.disjoint_left.mp (apart i j hne b) hv hw
    · exact Finset.disjoint_left.mp (reserved i j b) hv hw
    · exact Finset.disjoint_left.mp (reserved j i b) hw hv
    · exact Finset.disjoint_left.mp (terminalDis i j hne b b) hv hw
  have clean (i b) : Disjoint (A i b) F := by
    apply Finset.disjoint_left.mpr
    intro v hi hf
    rcases Finset.mem_union.mp hi with hs|ht
    · exact Finset.disjoint_left.mp (live i b) hs hf
    · exact (terminalLive i b v ht).2 hf
  have rowCard (i) : (∑ b, (A i b).card) = R.order i := by
    rw [← row i,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => Finset.card_union_of_disjoint (reserved i i b))
  apply physicalPartition_of_request_block_linkages hR hL z out good visits A belongs dis clean rowCard
  intro i b
  let v := (visits i).virtualEnd
  let r : RequestVisitDart R z i := (.inr v,true)
  let tail := (visits i).tail
  let K := requestBlockVisits R z out i r tail b
  let leave := fun d : RequestVisitDart R z i => requestVisitVertex R z out i (d.1,!d.2)
  let group := fun q : RequestVisitDart R z i × RequestVisitDart R z i => P.block (leave q.1)
  have sameFiber : visitBlockFiber (dartVisitPairs r tail r) group b = K := by
    ext q
    simp [visitBlockFiber,K,requestBlockVisits,visitEndpointSlot,group,leave]
  dsimp only
  rw [sameFiber]
  have distinct : ((r::tail).map Prod.fst).Nodup := List.nodup_cons.mpr
    ⟨fun h => ((visits i).covers (.inr v)).mp h rfl,(visits i).distinct⟩
  have covers (e : ConnectorVisitEdge G P (z i) (R.ends i)) : e ∈ (r::tail).map Prod.fst := by
    by_cases he : e = .inr v
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (((visits i).covers e).mpr he)
  obtain ⟨E,hE⟩ := request_block_visit_terminal_equiv R z out i hR (fun w => (hout w).1)
    (fun w => (hout w).2) r tail (visits i).chain distinct covers b
  obtain ⟨w,hw⟩ := supported_path_block_has_terminal R z out i hG hP (fun w => (hout w).1)
    (fun e => (hz i e).1) v b
  let mark : ↥K := (E.symm ⟨w,hw⟩).1
  let embed : ↥(T i b) ↪ ↥(A i b) := ⟨fun y => ⟨y.val,Finset.mem_union_right _ y.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun u : ↥(A i b) => u.val) eq)⟩
  let ends : ↥K × Bool ↪ ↥(A i b) := E.toEmbedding.trans embed
  have hrNat : 1 ≤ P.r := hP.1
  have hr : (1:ℝ) ≤ P.r := by exact_mod_cast hrNat
  have hr0 : (0:ℝ) < P.r := lt_of_lt_of_le zero_lt_one hr
  have hx : 0 < x b := lt_of_lt_of_le (by positivity : (0:ℝ) < α*P.r/2) (scale b).1
  have ell : C/α^6 ≤ (R.order i:ℝ) := threshold.trans (Nat.cast_le.mpr (hR.2.1 i))
  have smallB : B/α^6 ≤ (R.order i:ℝ) :=
    (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg ha.le 6)).trans ell
  have smallH : 16*H/(α/2)^6 ≤ (R.order i:ℝ) := by
    have h : 1024*H/α^6 ≤ (R.order i:ℝ) :=
      (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg ha.le 6)).trans ell
    calc
      _ = 1024*H/α^6 := by field_simp [ha.ne'] <;> ring
      _ ≤ _ := h
  have splitH := componentOrderPaysLocalBudget (show 0 < α/2 by positivity) hr hH.le smallH
  have powbound := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (α/2)*P.r)
    (show (α/2)*P.r ≤ x b by linarith only [(scale b).1]) 6
  have sample : H ≤ (x b)^6*(S i b).card := by
    have hh := (div_le_div_of_nonneg_left hH.le (pow_pos (mul_pos (by positivity) hr0) _) powbound).trans
      (splitH.trans (share i b))
    simpa only [mul_comm] using (div_le_iff₀ (pow_pos hx 6)).mp hh
  have load : (T i b).card ≤ 6*P.r+2 := (terminalCard i b).trans_le
    (ordinary_layer_terminal_load hp R i b (z i) (fun e => (hz i e).2))
  have loadR : ((T i b).card:ℝ) ≤ 6*P.r+2 := by exact_mod_cast load
  obtain ⟨anchors,paid⟩ := budgets (S i b) (T i b) E.toEmbedding α P.r (x b) (R.order i)
    ha ha1 hr (scale b).1 (scale b).2.1 (Nat.cast_nonneg _) (share i b) loadR smallB
  obtain ⟨p,localPaths,inside,cover,_,_⟩ := link G J F (S i b) (A i b) ends mark (x b) (δ b)
    Finset.subset_union_left (clean i b) hx (scale b).2.1 (scale b).2.2.1 (scale b).2.2.2
    sample anchors (rectangles i b) (degrees i b) paid
  refine ⟨p,?_,inside,cover⟩
  intro j
  obtain ⟨hc,hn,hf,hl⟩ := localPaths j
  exact ⟨hc,hn,hf.trans (congrArg some (hE (j,false))),hl.trans (congrArg some (hE (j,true)))⟩

end
end DenseVTSpanning
