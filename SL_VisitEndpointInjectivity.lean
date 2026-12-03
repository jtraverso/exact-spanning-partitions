module

public import SL_RequestVisitOrders
public import SL_DartPieceAssembly

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

private theorem unique_on_nodup_map {A B : Type*} (f : A → B) (l : List A)
    (hd : (l.map f).Nodup) {a b : A} (ha : a ∈ l) (hb : b ∈ l) (he : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons k t ih =>
    obtain ⟨hk,ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp ha with ha'|ha'
    · rcases List.mem_cons.mp hb with hb'|hb'
      · exact ha'.trans hb'.symm
      · exact (hk (List.mem_map.mpr ⟨b,hb',he.symm.trans (congrArg f ha')⟩)).elim
    · rcases List.mem_cons.mp hb with hb'|hb'
      · exact (hk (List.mem_map.mpr ⟨a,ha',he.trans (congrArg f hb')⟩)).elim
      · exact ih ht ha' hb'

private theorem visit_projections {D : Type*} (x y : D) (t : List D) :
    (dartVisitPairs x t y).map Prod.fst = x::t ∧
    (dartVisitPairs x t y).map Prod.snd = t ++ [y] := by
  induction t generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨hl,hr⟩ := ih a
    exact ⟨congrArg (List.cons x) hl,congrArg (List.cons a) hr⟩

theorem dart_visit_chain_blocks {D B : Type*} (enter leave : D → B)
    (x y : D) (t : List D) (hc : (x::(t++[y])).IsChain (fun u v => leave u = enter v)) :
    ∀ q ∈ dartVisitPairs x t y, leave q.1 = enter q.2 := by
  induction t generalizing x with
  | nil =>
    intro q hq
    obtain rfl : q = (x,y) := by simpa [dartVisitPairs] using hq
    exact (List.isChain_pair (R := fun u v : D => leave u = enter v)).mp hc
  | cons a l ih =>
    obtain ⟨hxa,ht⟩ := List.isChain_cons_cons.mp hc
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hm
    · exact hxa
    · exact ih a ht q hm

/-- The endpoint slot of one local visit: an exit on the left and an entry on the right. -/
def visitEndpointSlot {E : Type*} (q : (E × Bool) × (E × Bool)) (s : Bool) : E × Bool :=
  if s then q.2 else (q.1.1,!q.1.2)

/-- The two slots of all local visits use each endpoint of every tour edge exactly once,
including the only visit of a circuit consisting just of the virtual edge. -/
theorem closed_dart_visit_slots_bijective {E : Type*} [DecidableEq E]
    (r : E × Bool) (t : List (E × Bool))
    (hn : ((r::t).map Prod.fst).Nodup) (hcov : ∀ e : E, e ∈ (r::t).map Prod.fst) :
    Function.Bijective (fun w : ↥(dartVisitPairs r t r).toFinset × Bool =>
      visitEndpointSlot w.1.val w.2) := by
  classical
  let Q := dartVisitPairs r t r
  obtain ⟨hl,hr⟩ := visit_projections r r t
  have rot : (t ++ [r]).Perm (r::t) := List.perm_append_comm
  have memL {q : (E × Bool) × (E × Bool)} (h : q ∈ Q) : q.1 ∈ r::t := by
    rw [← hl]
    exact List.mem_map.mpr ⟨q,h,rfl⟩
  have memR {q : (E × Bool) × (E × Bool)} (h : q ∈ Q) : q.2 ∈ r::t := by
    apply rot.mem_iff.mp
    rw [← hr]
    exact List.mem_map.mpr ⟨q,h,rfl⟩
  have hLn : (Q.map (fun q => q.1.1)).Nodup := by
    simpa only [← hl,List.map_map,Function.comp_def,Q] using hn
  have hRn : (Q.map (fun q => q.2.1)).Nodup := by
    have h' := (rot.map Prod.fst).nodup_iff.mpr hn
    simpa only [← hr,List.map_map,Function.comp_def,Q] using h'
  constructor
  · rintro ⟨⟨p,hp⟩,s⟩ ⟨⟨q,hq⟩,u⟩ he
    have hP : p ∈ Q := List.mem_toFinset.mp hp
    have hQ : q ∈ Q := List.mem_toFinset.mp hq
    cases s <;> cases u
    · have eq := unique_on_nodup_map (fun a => a.1.1) Q hLn hP hQ (congrArg Prod.fst he)
      cases eq
      rfl
    · have key := congrArg (fun w : E × Bool => w.1) he
      have eq := unique_on_nodup_map Prod.fst (r::t) hn (memL hP) (memR hQ) key
      have hs : (!p.1.2) = q.2.2 := congrArg Prod.snd he
      rw [← eq] at hs
      cases h : p.1.2 <;> simp [h] at hs
    · have key := congrArg (fun w : E × Bool => w.1) he
      have eq := unique_on_nodup_map Prod.fst (r::t) hn (memR hP) (memL hQ) key
      have hs : p.2.2 = (!q.1.2) := congrArg Prod.snd he
      rw [eq] at hs
      cases h : q.1.2 <;> simp [h] at hs
    · have eq := unique_on_nodup_map (fun a => a.2.1) Q hRn hP hQ (congrArg Prod.fst he)
      cases eq
      rfl
  · rintro ⟨e,s⟩
    obtain ⟨⟨f,u⟩,hm,he⟩ := List.mem_map.mp (hcov e)
    change f = e at he
    subst f
    by_cases hs : u = s
    · subst s
      have h : (e,u) ∈ Q.map Prod.snd := hr.symm ▸ rot.mem_iff.mpr hm
      obtain ⟨q,hq,hv⟩ := List.mem_map.mp h
      exact ⟨(⟨q,List.mem_toFinset.mpr hq⟩,true),hv⟩
    · have h : (e,u) ∈ Q.map Prod.fst := hl.symm ▸ hm
      obtain ⟨q,hq,hv⟩ := List.mem_map.mp h
      have flip : (!u) = s := by cases u <;> cases s <;> simp_all
      refine ⟨(⟨q,List.mem_toFinset.mpr hq⟩,false),?_⟩
      change (q.1.1,!q.1.2) = (e,s)
      change q.1 = (e,u) at hv
      rw [hv]
      exact Prod.ext rfl flip

variable {n k L : ℕ} {G : SimpleGraph (V n)} {P : Partition n} {F : Finset (V n)}
variable (R : Request n k) (z : Fin k → PhysicalConnectorType G P → ℕ)
    (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (i : Fin k)

private theorem option_slot_value {A : Type*} (o : Option A) (u : ↥o.toFinset) : o = some u.val := by
  rcases u with ⟨x,hx⟩
  cases o with
  | none => simp at hx
  | some y =>
    have eq : x = y := by simpa using hx
    exact congrArg some eq.symm

private theorem virtual_value (u : ↥(R.ends i).toFinset) : R.ends i = some u.val :=
  option_slot_value _ u

private theorem virtual_in_ends (u : ↥(R.ends i).toFinset) (s : Bool) :
    (if s then u.val.2 else u.val.1) ∈ requestEndList R i := by
  rcases u with ⟨⟨a,b⟩,h⟩
  have e := virtual_value R i ⟨(a,b),h⟩
  cases s <;> simp [requestEndList,e]

/-- Actual physical vertices distinguish all connector and virtual slots of one request. -/
theorem request_visit_vertex_injective (hR : Compatible G F L R)
    (avoid : ∀ w, out w ∉ F ∪ (Terminals R).toFinset) :
    Function.Injective (requestVisitVertex R z out i) := by
  classical
  have diff (u : Σ e : PhysicalConnectorType G P, Fin (z i e)) (s : Bool)
      (v : ↥(R.ends i).toFinset) (d : Bool) :
      out (⟨u.1,i,u.2⟩,s) ≠ (if d then v.val.2 else v.val.1) := by
    intro h
    apply avoid (⟨u.1,i,u.2⟩,s)
    apply Finset.mem_union_right
    rw [h]
    exact List.mem_toFinset.mpr ((request_end_lists_spec hR).2.2 i _ (virtual_in_ends R i v d)).1
  rintro ⟨a,s⟩ ⟨b,d⟩ h
  rcases a with u|v <;> rcases b with w|x
  · rcases u with ⟨e,j⟩
    rcases w with ⟨f,m⟩
    have eq := out.injective h
    have ef : e = f := congrArg (fun u : PhysicalConnectorCopies G P z × Bool => u.1.1) eq
    subst f
    have jm : j = m := Fin.ext (congrArg (fun u : PhysicalConnectorCopies G P z × Bool => u.1.2.2.val) eq)
    have sd : s = d := congrArg Prod.snd eq
    subst m
    subst d
    rfl
  · exact (diff u s x d h).elim
  · exact (diff w d v s h.symm).elim
  · have eq : v = x := Subtype.ext (Option.some.inj ((virtual_value R i v).symm.trans (virtual_value R i x)))
    subst x
    obtain ⟨⟨a,b⟩,hv⟩ := v
    have he := virtual_value R i ⟨(a,b),hv⟩
    have distinct : a ≠ b := by simpa [requestEndList,he] using (request_end_lists_spec hR).1 i
    cases s <;> cases d <;> simp_all [requestVisitVertex]

abbrev RequestVisitDart := ConnectorVisitEdge G P (z i) (R.ends i) × Bool

/-- Group the successive dart pairs by the physical block of their first (exit) terminal. -/
def requestBlockVisits (r : RequestVisitDart R z i) (t : List (RequestVisitDart R z i))
    (b : Fin P.r) : Finset (RequestVisitDart R z i × RequestVisitDart R z i) :=
  (dartVisitPairs r t r).toFinset.filter
    (fun q => P.block (requestVisitVertex R z out i (visitEndpointSlot q false)) = b)

private theorem request_slot_terminal_iff
    (coord : ∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2) (b : Fin P.r) (x : V n) :
    x ∈ componentBlockTerminals z out R i b ↔
      P.block x = b ∧ ∃ d, requestVisitVertex R z out i d = x := by
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨e,j,s,eq,rfl⟩ := (block_connector_terminals_mem z out i b x).mp h
      exact ⟨(coord _).trans eq.symm,⟨(.inl ⟨e,j⟩,s),rfl⟩⟩
    · obtain ⟨hm,hb⟩ := Finset.mem_filter.mp h
      have hx := List.mem_toFinset.mp hm
      refine ⟨hb,?_⟩
      have existsPair : ∃ w, R.ends i = some w := by
        cases he : R.ends i with
        | none => simp [requestEndList,he] at hx
        | some w => exact ⟨w,rfl⟩
      obtain ⟨⟨a,c⟩,he⟩ := existsPair
      have hv : (a,c) ∈ (R.ends i).toFinset := by simp [he]
      have hh : x = a ∨ x = c := by simpa [requestEndList,he] using hx
      rcases hh with ha|hc
      · exact ⟨(.inr ⟨(a,c),hv⟩,false),ha.symm⟩
      · exact ⟨(.inr ⟨(a,c),hv⟩,true),hc.symm⟩
  · rintro ⟨hb,⟨⟨u,s⟩,rfl⟩⟩
    rcases u with ⟨e,j⟩|w
    · apply Finset.mem_union_left
      apply (block_connector_terminals_mem z out i b _).mpr
      exact ⟨e,j,s,hb.symm.trans (coord _),rfl⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (virtual_in_ends R i w s),hb⟩)

/-- A certified closed tour induces precisely two distinct physical terminals per local visit.
The equivalence is with the terminal set actually charged in the same quota table. -/
theorem request_block_visit_terminal_equiv (hR : Compatible G F L R)
    (coord : ∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2)
    (avoid : ∀ w, out w ∉ F ∪ (Terminals R).toFinset)
    (r : RequestVisitDart R z i) (t : List (RequestVisitDart R z i))
    (chain : (r::(t++[r])).IsChain (terminalDartStep (fun w => P.block (requestVisitVertex R z out i w))))
    (hn : ((r::t).map Prod.fst).Nodup)
    (hcov : ∀ e, e ∈ (r::t).map Prod.fst) (b : Fin P.r) :
    ∃ e : (↥(requestBlockVisits R z out i r t b) × Bool) ≃ ↥(componentBlockTerminals z out R i b),
      ∀ w, (e w).val = requestVisitVertex R z out i (visitEndpointSlot w.1.val w.2) := by
  classical
  let f := requestVisitVertex R z out i
  have hf := request_visit_vertex_injective R z out i hR avoid
  have hs := closed_dart_visit_slots_bijective r t hn hcov
  have blocks {q : RequestVisitDart R z i × RequestVisitDart R z i} (hq : q ∈ dartVisitPairs r t r)
      (s : Bool) : P.block (f (visitEndpointSlot q s)) = P.block (f (visitEndpointSlot q false)) := by
    cases s
    · rfl
    · exact (dart_visit_chain_blocks (fun d => P.block (f d)) (fun d => P.block (f (d.1,!d.2)))
        r r t chain q hq).symm
  let g (w : ↥(requestBlockVisits R z out i r t b) × Bool) : ↥(componentBlockTerminals z out R i b) :=
    ⟨f (visitEndpointSlot w.1.val w.2),by
      obtain ⟨hq,hb⟩ := Finset.mem_filter.mp w.1.property
      exact (request_slot_terminal_iff R z out i coord b _).mpr
        ⟨(blocks (List.mem_toFinset.mp hq) w.2).trans hb,⟨_,rfl⟩⟩⟩
  have inj : Function.Injective g := by
    rintro ⟨⟨q,hq⟩,s⟩ ⟨⟨p,hp⟩,d⟩ h
    let a : ↥(dartVisitPairs r t r).toFinset := ⟨q,(Finset.mem_filter.mp hq).1⟩
    let c : ↥(dartVisitPairs r t r).toFinset := ⟨p,(Finset.mem_filter.mp hp).1⟩
    have eq : (a,s) = (c,d) := hs.1 (hf (congrArg Subtype.val h))
    exact Prod.ext (Subtype.ext (congrArg (fun w : ↥(dartVisitPairs r t r).toFinset × Bool => w.1.val) eq))
      (congrArg (fun w : ↥(dartVisitPairs r t r).toFinset × Bool => w.2) eq)
  have surj : Function.Surjective g := by
    rintro ⟨x,hx⟩
    obtain ⟨hb,d,hd⟩ := (request_slot_terminal_iff R z out i coord b x).mp hx
    obtain ⟨⟨q,s⟩,hq⟩ := hs.2 d
    have eq : f (visitEndpointSlot q.val s) = x := (congrArg f hq).trans hd
    have qmem : q.val ∈ requestBlockVisits R z out i r t b := Finset.mem_filter.mpr
      ⟨q.property,(blocks (List.mem_toFinset.mp q.property) s).symm.trans ((congrArg P.block eq).trans hb)⟩
    exact ⟨(⟨q.val,qmem⟩,s),Subtype.ext eq⟩
  exact ⟨Equiv.ofBijective g ⟨inj,surj⟩,fun _ => rfl⟩

/-- The quota's terminal charge is exactly twice the number of local path pairs. -/
theorem request_block_visit_double_card (hR : Compatible G F L R)
    (coord : ∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2)
    (avoid : ∀ w, out w ∉ F ∪ (Terminals R).toFinset)
    (r : RequestVisitDart R z i) (t : List (RequestVisitDart R z i))
    (chain : (r::(t++[r])).IsChain (terminalDartStep (fun w => P.block (requestVisitVertex R z out i w))))
    (hn : ((r::t).map Prod.fst).Nodup)
    (hcov : ∀ e, e ∈ (r::t).map Prod.fst) (b : Fin P.r) :
    (requestBlockVisits R z out i r t b).card * 2 = (componentBlockTerminals z out R i b).card := by
  obtain ⟨e,_⟩ := request_block_visit_terminal_equiv R z out i hR coord avoid r t chain hn hcov b
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] using Fintype.card_congr e


/-- Every physical block owns a terminal in each rooted path tour of positive support.
The first prescribed end covers its own block even when the connector family is empty. -/
theorem supported_path_block_has_terminal {α : ℝ} (hG : Host α G) (hP : Admissible α G P)
    (coord : ∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2)
    (pos : ∀ e, 0 < z i e) (v : ↥(R.ends i).toFinset) (b : Fin P.r) :
    (componentBlockTerminals z out R i b).Nonempty := by
  classical
  by_cases eq : P.block v.val.1 = b
  · exact ⟨v.val.1,(request_slot_terminal_iff R z out i coord b _).mpr
      ⟨eq,⟨(.inr v,false),rfl⟩⟩⟩
  · have proper : ({b} : Finset (Fin P.r)) ≠ Finset.univ := by
      intro he
      have hb : P.block v.val.1 ∈ ({b} : Finset (Fin P.r)) := he ▸ Finset.mem_univ _
      exact eq (Finset.mem_singleton.mp hb)
    obtain ⟨e,s,hs,_⟩ := physical_connector_cut_crossing hG hP b {b} (Finset.mem_singleton_self b) proper
    let j : Fin (z i e) := ⟨0,pos e⟩
    refine ⟨out (⟨e,i,j⟩,s),Finset.mem_union_left _ ((block_connector_terminals_mem z out i b _).mpr ?_)⟩
    exact ⟨e,j,s,(Finset.mem_singleton.mp hs).symm,rfl⟩

/-- Choose one rooted tour for the component. Its original cut and edge-coverage
certificates and all its nonempty blockwise equivalences hold simultaneously. -/
theorem supported_path_block_visit_data {α : ℝ} (hG : Host α G) (hP : Admissible α G P)
    (hR : Compatible G F L R)
    (coord : ∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2)
    (avoid : ∀ w, out w ∉ F ∪ (Terminals R).toFinset)
    (pos : ∀ e, 0 < z i e) (order : PhysicalPathVisitOrder R z out i) :
    ∃ (v : ↥(R.ends i).toFinset) (t : List (RequestVisitDart R z i)),
      let r : RequestVisitDart R z i := (.inr v,true)
      (r::(t++[r])).IsChain (terminalDartStep (fun w => P.block (requestVisitVertex R z out i w))) ∧
      (t.map Prod.fst).Nodup ∧ (∀ e, e ∈ t.map Prod.fst ↔ e ≠ .inr v) ∧
      ∀ b, (requestBlockVisits R z out i r t b).Nonempty ∧
        ∃ E : (↥(requestBlockVisits R z out i r t b) × Bool) ≃ ↥(componentBlockTerminals z out R i b),
          ∀ w, (E w).val = requestVisitVertex R z out i (visitEndpointSlot w.1.val w.2) := by
  classical
  obtain ⟨v,t,chain,ht,cover⟩ := order
  let r : RequestVisitDart R z i := (.inr v,true)
  have nd : ((r::t).map Prod.fst).Nodup := List.nodup_cons.mpr
    ⟨fun h => (cover (.inr v)).mp h rfl,ht⟩
  have all (e : ConnectorVisitEdge G P (z i) (R.ends i)) : e ∈ (r::t).map Prod.fst := by
    by_cases he : e = .inr v
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ ((cover e).mpr he)
  refine ⟨v,t,chain,ht,cover,?_⟩
  intro b
  obtain ⟨E,hE⟩ := request_block_visit_terminal_equiv R z out i hR coord avoid r t chain nd all b
  obtain ⟨x,hx⟩ := supported_path_block_has_terminal R z out i hG hP coord pos v b
  let q := (E.symm ⟨x,hx⟩).1
  exact ⟨⟨q.val,q.property⟩,E,hE⟩

end
end DenseVTSpanning
