module

public import SL_VisitBlockFibers
public import SL_VisitEndpointInjectivity

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {n t : ℕ} {G : SimpleGraph (V n)} {P : Partition n}

/-- Retain an actual cut of the Euler tour so that anchors, sampled layers and
local linkages may all depend on the same choice of ordered connector copies. -/
structure ChosenPathVisitOrder (R : Request n t) (z : Fin t → PhysicalConnectorType G P → ℕ)
    (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (i : Fin t) where
  virtualEnd : ↥(R.ends i).toFinset
  tail : List (RequestVisitDart R z i)
  chain : let r : RequestVisitDart R z i := (.inr virtualEnd,true)
    (r :: (tail ++ [r])).IsChain (terminalDartStep (fun w => P.block (requestVisitVertex R z out i w)))
  distinct : (tail.map Prod.fst).Nodup
  covers : ∀ e, e ∈ tail.map Prod.fst ↔ e ≠ .inr virtualEnd

theorem choose_path_visit_order {R : Request n t} {z : Fin t → PhysicalConnectorType G P → ℕ}
    {out : PhysicalConnectorCopies G P z × Bool ↪ V n} {i : Fin t}
    (h : PhysicalPathVisitOrder R z out i) : Nonempty (ChosenPathVisitOrder R z out i) := by
  obtain ⟨v,tail,hc,hd,hs⟩ := h
  exact ⟨⟨v,tail,hc,hd,hs⟩⟩

private theorem virtual_pair_eq {U : Type*} {o : Option U} (u : ↥o.toFinset) :
    o = some u.val := by
  rcases u with ⟨x,hx⟩
  cases o with
  | none => simp at hx
  | some y =>
    have he : x = y := by simpa using hx
    exact congrArg some he.symm

/-- Once the actual visits have been routed in each cell, the virtual root
gives the prescribed ends and every intervening transition uses its selected
surviving physical connector, in whichever direction the Euler tour traverses it. -/
theorem physicalPartition_of_request_block_linkages {L : ℕ} {R : Request n t}
    {J : SimpleGraph (V n)} {F : Finset (V n)}
    (hR : Compatible G F L R) (hL : 2 ≤ L)
    (z : Fin t → PhysicalConnectorType G P → ℕ) (out : PhysicalConnectorCopies G P z × Bool ↪ V n)
    (good : ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)))
    (visits : ∀ i, ChosenPathVisitOrder R z out i)
    (A : Fin t → Fin P.r → Finset (V n))
    (belongs : ∀ i b v, v ∈ A i b → P.block v = b)
    (dis : ∀ i j, i ≠ j → ∀ b, Disjoint (A i b) (A j b))
    (clean : ∀ i b, Disjoint (A i b) F)
    (card : ∀ i, (∑ b, (A i b).card) = R.order i)
    (route : ∀ i b,
      let root : RequestVisitDart R z i := (.inr (visits i).virtualEnd,true)
      let Q := dartVisitPairs root (visits i).tail root
      let leave := fun d : RequestVisitDart R z i => requestVisitVertex R z out i (d.1,!d.2)
      let group := fun q : RequestVisitDart R z i × RequestVisitDart R z i => P.block (leave q.1)
      ∃ p : ↥(visitBlockFiber Q group b) → List (V n),
        (∀ j, (p j).IsChain (GoodEdge G J F) ∧ (p j).Nodup ∧
          (p j).head? = some (leave j.val.1) ∧
          (p j).getLast? = some (requestVisitVertex R z out i j.val.2)) ∧
        (∀ j v, v ∈ p j → v ∈ A i b) ∧ (∀ v ∈ A i b, ∃! j, v ∈ p j)) :
    PhysicalPartition G J F R := by
  classical
  let root (i : Fin t) : RequestVisitDart R z i := (.inr (visits i).virtualEnd,true)
  let leave (i : Fin t) (d : RequestVisitDart R z i) := requestVisitVertex R z out i (d.1,!d.2)
  apply physicalPartition_of_block_visit_linkages G J F R hR.2.2.1 P.block A belongs dis clean card
    (RequestVisitDart R z) (requestVisitVertex R z out) leave root (fun i => (visits i).tail)
  · intro i
    apply List.Nodup.of_map Prod.fst
    apply List.nodup_cons.mpr
    refine ⟨?_,(visits i).distinct⟩
    intro h
    exact ((visits i).covers _).mp h rfl
  · intro i d hd
    rcases d with ⟨x,s⟩
    cases x with
    | inl u =>
      let j : PhysicalConnectorCopies G P z := ⟨u.1,i,u.2⟩
      have hj := good j
      cases s with
      | false => exact hj
      | true =>
        exact ⟨hj.2.1,hj.1,hj.2.2.1.symm,fun e => hj.2.2.2 e.symm⟩
    | inr v =>
      have hm : Sum.inr v ∈ (visits i).tail.map Prod.fst :=
        List.mem_map.mpr ⟨(.inr v,s),hd,rfl⟩
      have he : v = (visits i).virtualEnd := Subtype.ext
        (Option.some.inj ((virtual_pair_eq v).symm.trans (virtual_pair_eq (visits i).virtualEnd)))
      exact (((visits i).covers _).mp hm (congrArg Sum.inr he)).elim
  · intro i
    have hv := virtual_pair_eq (visits i).virtualEnd
    split
    · grind
    · refine ⟨hL.trans (hR.2.1 i),?_,?_⟩
      · change (visits i).virtualEnd.val.1 = _
        grind
      · change (visits i).virtualEnd.val.2 = _
        grind
  · exact route

end
end DenseVTSpanning
