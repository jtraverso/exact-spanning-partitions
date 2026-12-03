module

public import SL_RequestEndLists
public import SL_OrdinaryPlan
public import SL_RealizePhysicalTypes

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {n t : ℕ} {G : SimpleGraph (V n)} {P : Partition n}

/-- Count the actual original terminals lying in the block. -/
theorem request_block_end_card {L : ℕ} {F : Finset (V n)} (R : Request n t)
    (hR : Compatible G F L R) (i : Fin t) (b : Fin P.r) :
    ((requestEndList R i).toFinset.filter (fun v => P.block v = b)).card =
      ordinaryRequestBlockEnds P R i b := by
  have nd := (request_end_lists_spec hR).1 i
  cases he : R.ends i with
  | none => simp [requestEndList,ordinaryRequestBlockEnds,he]
  | some p =>
    obtain ⟨u,v⟩ := p
    have ne : u ≠ v := by simpa [requestEndList,he] using nd
    simp only [requestEndList,ordinaryRequestBlockEnds,he,List.toFinset_cons,List.toFinset_nil]
    rw [Finset.card_eq_sum_ones,Finset.sum_filter,
      Finset.sum_insert (by simpa using ne : u ∉ insert v (∅ : Finset (V n))),
      Finset.sum_insert (by simp : v ∉ (∅ : Finset (V n))),Finset.sum_empty,Nat.add_zero]
    have sym (x y : Fin P.r) : (if x = y then 1 else 0 : ℕ) = (if y = x then 1 else 0) := by
      by_cases h : x = y
      · subst y; rfl
      · simp [h,Ne.symm h]
    exact congrArg₂ Nat.add (sym (P.block u) b) (sym (P.block v) b)

variable (z : Fin t → PhysicalConnectorType G P → ℕ)
  (out : PhysicalConnectorCopies G P z × Bool ↪ V n)

abbrev BlockEndSlots (i : Fin t) (b : Fin P.r) :=
  Σ e : PhysicalConnectorType G P, Fin (z i e) ×
    ↥(Finset.univ.filter (fun d : Bool => b = physicalConnectorEnds G P e d))

def slotEndpoint (i : Fin t) (b : Fin P.r) :
    BlockEndSlots z i b ↪ V n where
  toFun := fun ⟨e,k,d⟩ => out (⟨e,i,k⟩,d.val)
  inj' := by
    rintro ⟨e,k,d⟩ ⟨e',k',d'⟩ he
    have h := out.injective he
    have heq : e = e' := congrArg (fun w : PhysicalConnectorCopies G P z × Bool => w.1.1) h
    subst e'
    have hk : k.val = k'.val := congrArg (fun w : PhysicalConnectorCopies G P z × Bool => w.1.2.2.val) h
    have hk' : k = k' := Fin.ext hk
    have hd : d.val = d'.val := congrArg (fun w : PhysicalConnectorCopies G P z × Bool => w.2) h
    have hd' : d = d' := Subtype.ext hd
    subst k'
    subst d'
    rfl

/-- The terminals supplied by actual connector edges of the component. -/
def blockConnectorTerminals (i : Fin t) (b : Fin P.r) :=
  Finset.univ.map (slotEndpoint z out i b)

theorem block_connector_terminals_mem (i : Fin t) (b : Fin P.r) (v : V n) :
    v ∈ blockConnectorTerminals z out i b ↔
      ∃ (e : PhysicalConnectorType G P) (k : Fin (z i e)) (d : Bool), b = physicalConnectorEnds G P e d ∧ out (⟨e,i,k⟩,d) = v := by
  constructor
  · rintro h
    obtain ⟨⟨e,k,d⟩,_,eq⟩ := Finset.mem_map.mp h
    exact ⟨e,k,d.val,(Finset.mem_filter.mp d.property).2,eq⟩
  · rintro ⟨e,k,d,h,eq⟩
    exact Finset.mem_map.mpr ⟨⟨e,k,⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩⟩,
      Finset.mem_univ _,eq⟩

theorem block_connector_terminals_card (i : Fin t) (b : Fin P.r) :
    (blockConnectorTerminals z out i b).card = ∑ e, z i e * ordinaryConnectorIncidence G P e b := by
  have hc (e : PhysicalConnectorType G P) : (Finset.univ.filter
      (fun d : Bool => b = physicalConnectorEnds G P e d)).card = ordinaryConnectorIncidence G P e b := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_bool] <;>
      simp [ordinaryConnectorIncidence,Nat.add_comm]
  simp only [blockConnectorTerminals,Finset.card_map,Finset.card_univ,BlockEndSlots,
    Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,hc]

def componentBlockTerminals (R : Request n t) (i : Fin t) (b : Fin P.r) : Finset (V n) :=
  blockConnectorTerminals z out i b ∪ ((requestEndList R i).toFinset.filter (fun v => P.block v = b))

/-- These concrete terminal sets have the counts used in the quota table.
They lie in the correct surviving block and have a unique component owner. -/
theorem component_block_terminals_spec {L : ℕ} {F : Finset (V n)} {R : Request n t}
    (hR : Compatible G F L R)
    (hout : ∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧
      out w ∉ F ∪ (Terminals R).toFinset) :
    (∀ i b, (componentBlockTerminals z out R i b).card =
      (∑ e, z i e * ordinaryConnectorIncidence G P e b) + ordinaryRequestBlockEnds P R i b) ∧
    (∀ i b v, v ∈ componentBlockTerminals z out R i b → P.block v = b ∧ v ∉ F) ∧
    ∀ i j, i ≠ j → ∀ b c, Disjoint (componentBlockTerminals z out R i b)
      (componentBlockTerminals z out R j c) := by
  obtain ⟨_,distinct,orig⟩ := request_end_lists_spec hR
  have avoid (i b v) (hv : v ∈ blockConnectorTerminals z out i b) :
      P.block v = b ∧ v ∉ F ∪ (Terminals R).toFinset := by
    obtain ⟨e,k,d,eq,rfl⟩ := (block_connector_terminals_mem z out i b v).mp hv
    exact ⟨(hout _).1.trans eq.symm,(hout _).2⟩
  have diff (i j b c) : Disjoint (blockConnectorTerminals z out i b)
      ((requestEndList R j).toFinset.filter (fun v => P.block v = c)) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (avoid i b v hv).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr
      (orig j v (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)).1))
  refine ⟨fun i b => ?_,?_,?_⟩
  · rw [componentBlockTerminals,Finset.card_union_of_disjoint (diff i i b b),
      block_connector_terminals_card,request_block_end_card R hR]
  · intro i b v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · exact ⟨(avoid i b v hv).1,fun h => (avoid i b v hv).2 (Finset.mem_union_left _ h)⟩
    · exact ⟨(Finset.mem_filter.mp hv).2,(orig i v (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1)).2⟩
  · intro i j hij b c
    apply Finset.disjoint_left.mpr
    intro v hv hw
    rcases Finset.mem_union.mp hv with h|h <;> rcases Finset.mem_union.mp hw with k|k
    · obtain ⟨e,a,d,_,eq⟩ := (block_connector_terminals_mem z out i b v).mp h
      obtain ⟨e',a',d',_,eq'⟩ := (block_connector_terminals_mem z out j c v).mp k
      exact hij (congrArg (fun w : PhysicalConnectorCopies G P z × Bool => w.1.2.1)
        (out.injective (eq.trans eq'.symm)))
    · exact Finset.disjoint_left.mp (diff i j b c) h k
    · exact Finset.disjoint_left.mp (diff j i c b) k h
    · exact Finset.disjoint_left.mp (distinct i j hij) (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp k).1

end
end DenseVTSpanning
