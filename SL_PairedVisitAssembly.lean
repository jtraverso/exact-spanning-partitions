module

public import SL_PairedVisitRouter
public import SL_PairedVisitImbalance
public import SL_RequestBlockAssembly

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Route every visit on its own paired physical layer. The column equation
for the selected connectors supplies the signed same-side count; after all
local paths are restored they concatenate in the original tour order. -/
theorem physicalPartition_of_paired_visit_samples : ∃ H : ℝ, 0 < H ∧
    ∀ {n t L : ℕ} {G J : SimpleGraph (V n)} {P : Partition n} {F : Finset (V n)}
      {R : Request n t} {α : ℝ}, Host α G → Admissible α G P → P.paired = true →
      Compatible G F L R → 2 ≤ L →
      ∀ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
        (out : PhysicalConnectorCopies G P z × Bool ↪ V n),
      (∀ i e, 0 < z i e) →
      (∀ i b, (∑ e, (z i e:ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
        (physicalConnectorSigns G P) e b) = 2*h i b - requestBlockEnds P R i b) →
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) →
      (∀ j, GoodEdge G J F (out (j,false)) (out (j,true))) →
      (∀ i, PhysicalPathVisitOrder R z out i) →
      ∀ (A B S T : Fin t → Fin P.r → Finset (V n)) (x δ : Fin P.r → ℝ),
      let term := componentBlockTerminals z out R
      let lay := fun i b => A i b ∪ B i b
      let rel := survivingRectangleRelation G.Adj J.Adj (fun _ => none)
      (∀ i b v, v ∈ A i b → P.block v = b ∧ P.side v = false) →
      (∀ i b v, v ∈ B i b → P.block v = b ∧ P.side v = true) →
      (∀ i j, i ≠ j → ∀ b, Disjoint (lay i b) (lay j b)) →
      (∀ i b, Disjoint (lay i b) F) →
      (∀ i, (∑ b, (lay i b).card) = R.order i) →
      (∀ i b, (B i b).card - ((A i b).card:ℤ) = h i b) →
      (∀ i b, term i b ⊆ lay i b) →
      (∀ i b, Disjoint (term i b) (S i b ∪ T i b)) →
      (∀ i b, S i b ⊆ A i b ∧ T i b ⊆ B i b) →
      (∀ b, 0 < x b ∧ x b ≤ 1 ∧ x b/2 ≤ δ b ∧ δ b ≤ x b) →
      (∀ i b, H ≤ (x b)^6*(S i b).card) →
      (∀ i b, ((A i b).card:ℝ) ≤ (1+narrowSampleGain (x b)/8)*(S i b).card) →
      (∀ i b, TwoSidedRectangle rel (S i b) (T i b) (narrowSampleGain (x b))
        (narrowSampleMass (x b)) (narrowSampleWindow (x b))) →
      (∀ i b u, u ∈ A i b → neighborCountRange (T i b) (rel u) (δ b) 2) →
      (∀ i b v, v ∈ B i b → neighborCountRange (S i b) (fun u => rel u v) (δ b) 2) →
      (∀ i b, ((term i b).card:ℝ) ≤ (narrowSampleGain (x b)/2)^2*(S i b).card/128) →
      PhysicalPartition G J F R := by
  obtain ⟨H,hH,link⟩ := physical_paired_sampled_visit_linkage
  refine ⟨H,hH,?_⟩
  intro n t L G J P F R α host adm hp hR hL h z out hz flow coords good orders
    A B S T x δ term lay rel left right apart live row diff anchors free sub scale paid size rect rows cols count
  classical
  let visits (i : Fin t) := Classical.choice (choose_path_visit_order (orders i))
  have location (i b v) (hv : v ∈ lay i b) : P.block v = b := by
    rcases Finset.mem_union.mp hv with hm|hm
    · exact (left i b v hm).1
    · exact (right i b v hm).1
  apply physicalPartition_of_request_block_linkages hR hL z out good visits lay location apart live row
  intro i b
  let v := (visits i).virtualEnd
  let r : RequestVisitDart R z i := (.inr v,true)
  let tail := (visits i).tail
  let K := requestBlockVisits R z out i r tail b
  let vertex := requestVisitVertex R z out i
  let side := fun q d => P.side (vertex (visitEndpointSlot q d))
  let leave := fun d : RequestVisitDart R z i => requestVisitVertex R z out i (d.1,!d.2)
  let group := fun q : RequestVisitDart R z i × RequestVisitDart R z i => P.block (leave q.1)
  have sameFiber : visitBlockFiber (dartVisitPairs r tail r) group b = K := by
    ext q
    simp [visitBlockFiber,K,requestBlockVisits,visitEndpointSlot,group,leave]
  dsimp only
  rw [sameFiber]
  have distinct : ((r::tail).map Prod.fst).Nodup := List.nodup_cons.mpr
    ⟨fun hm => ((visits i).covers (.inr v)).mp hm rfl,(visits i).distinct⟩
  have covers (e : ConnectorVisitEdge G P (z i) (R.ends i)) : e ∈ (r::tail).map Prod.fst := by
    by_cases he : e = .inr v
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (((visits i).covers e).mpr he)
  have coord (w) : P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 := congrArg Prod.fst (coords w).1
  obtain ⟨E,hE⟩ := request_block_visit_terminal_equiv R z out i hR coord
    (fun w => (coords w).2) r tail (visits i).chain distinct covers b
  obtain ⟨w,hw⟩ := supported_path_block_has_terminal R z out i host adm coord (hz i) v b
  let mark : ↥K := (E.symm ⟨w,hw⟩).1
  let incl : ↥(term i b) ↪ ↥(lay i b) := ⟨fun u => ⟨u.val,anchors i b u.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun u : ↥(lay i b) => u.val) he)⟩
  let ends : ↥K × Bool ↪ ↥(lay i b) := E.toEmbedding.trans incl
  have eval (q : ↥K) (d : Bool) : (ends (q,d)).val = vertex (visitEndpointSlot q.val d) := hE (q,d)
  have nohit (q : ↥K) : (ends (q,false)).val ∉ S i b ∪ T i b :=
    Finset.disjoint_left.mp (free i b) (E (q,false)).property
  have parts (d : Bool) : (lay i b).filter (fun u => P.side u = d) = (if d then B i b else A i b) := by
    ext u
    constructor
    · intro hu
      obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hu
      rcases Finset.mem_union.mp hm with hl|hr
      · have he := (left i b u hl).2
        simpa only [← hs,he,Bool.false_eq_true,if_false] using hl
      · have he := (right i b u hr).2
        simpa only [← hs,he,if_true] using hr
    · intro hu
      cases d with
      | true => exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hu,(right i b u hu).2⟩
      | false => exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hu,(left i b u hu).2⟩
  have splitCount (d : Bool) :
      (Finset.univ.filter (fun q : ↥K => P.side (ends (q,false)).val = d ∧ P.side (ends (q,true)).val = d)).card =
      (K.filter (fun q => side q false = d ∧ side q true = d)).card := by
    let X := Finset.univ.filter (fun q : ↥K => P.side (ends (q,false)).val = d ∧ P.side (ends (q,true)).val = d)
    let Y := K.filter (fun q => side q false = d ∧ side q true = d)
    let inc : ↥K ↪ _ := ⟨Subtype.val,Subtype.val_injective⟩
    have image : X.map inc = Y := by
      ext q
      constructor
      · intro hm
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm
        obtain ⟨hs,ht⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨j.property,
          (congrArg P.side (eval j false)).symm.trans hs,(congrArg P.side (eval j true)).symm.trans ht⟩
      · intro hm
        obtain ⟨hq,hs,ht⟩ := Finset.mem_filter.mp hm
        let j : ↥K := ⟨q,hq⟩
        exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (congrArg P.side (eval j false)).trans hs,(congrArg P.side (eval j true)).trans ht⟩,rfl⟩
    simpa only [Finset.card_map] using congrArg Finset.card image
  have discrepancy := paired_visit_same_side_difference R z out i hp (fun w => (coords w).1)
    r tail (visits i).chain distinct covers b (h i b) (flow i b)
  have bal : ((B i b).card:ℤ) - ((A i b).card:ℤ) =
      ((Finset.univ.filter (fun q : ↥K => P.side (ends (q,false)).val = true ∧ P.side (ends (q,true)).val = true)).card:ℤ) -
      ((Finset.univ.filter (fun q : ↥K => P.side (ends (q,false)).val = false ∧ P.side (ends (q,true)).val = false)).card:ℤ) := by
    rw [splitCount true,splitCount false]
    exact (diff i b).trans discrepancy.symm
  have vk : Fintype.card ↥K ≤ (term i b).card := by
    have inj : Function.Injective (fun q : ↥K => E (q,false)) := fun _ _ he => congrArg Prod.fst (E.injective he)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj
  have use := link G J F (lay i b) (S i b) (T i b) P.side ends mark (fun _ => none) (x b) (δ b)
  dsimp only at use
  rw [parts false,parts true] at use
  obtain ⟨p,route,inside,cover⟩ := use (sub i b).1 (sub i b).2 (live i b) nohit bal (scale b).1
    (scale b).2.1 (scale b).2.2.1 (scale b).2.2.2 (paid i b) (size i b) (rect i b)
    (rows i b) (cols i b) ((Nat.cast_le.mpr vk).trans (count i b))
  refine ⟨p,?_,inside,cover⟩
  intro j
  obtain ⟨hc,hn,hf,hl⟩ := route j
  exact ⟨hc,hn,hf.trans (congrArg some (eval j false)),hl.trans (congrArg some (eval j true))⟩

end
end DenseVTSpanning
