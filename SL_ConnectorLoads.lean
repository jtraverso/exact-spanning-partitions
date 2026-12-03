module

public import SL_DisjointConnectors

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {I : Type*} [Fintype I]

private def possibleConnectorCells (P : Partition n) : Finset (Fin P.r × Bool) :=
  if P.paired then Finset.univ else (Finset.univ : Finset (Fin P.r)).image (fun a => (a,false))

private theorem connectorCell_mem (P : Partition n) (u : V n) : connectorCell P u ∈ possibleConnectorCells P := by
  cases hp : P.paired <;> simp [possibleConnectorCells,connectorCell,hp]

private theorem possibleConnectorCells_card (P : Partition n) :
    (possibleConnectorCells P).card = connectorCellCount P := by
  cases hp : P.paired with
  | false =>
    have hi : Function.Injective (fun a : Fin P.r => (a,false)) := fun _ _ h => congrArg Prod.fst h
    simp [possibleConnectorCells,connectorCellCount,hp,Finset.card_image_of_injective _ hi]
  | true => simp [possibleConnectorCells,connectorCellCount,hp,Nat.mul_comm]

def connectorTypeLoad (P : Partition n) (req : I × Bool → V n) (a b : Fin P.r × Bool) : ℕ :=
  (Finset.univ.filter (fun j : I => connectorCell P (req (j,false)) = a ∧
    connectorCell P (req (j,true)) = b)).card

private theorem connectorEndpointCount (P : Partition n) (req : I × Bool → V n) (B : ℕ)
    (load : ∀ a b, connectorTypeLoad P req a b ≤ B) (v : Fin P.r × Bool) (b : Bool) :
    (Finset.univ.filter (fun j : I => connectorCell P (req (j,b)) = v)).card ≤ connectorCellCount P * B := by
  let s := Finset.univ.filter (fun j : I => connectorCell P (req (j,b)) = v)
  let opp (j : I) := connectorCell P (req (j,!b))
  have m : (s : Set I).MapsTo opp (possibleConnectorCells P) := fun j _ => connectorCell_mem P _
  calc
    s.card = ∑ a ∈ possibleConnectorCells P, (s.filter (fun j => opp j = a)).card :=
      Finset.card_eq_sum_card_fiberwise m
    _ ≤ ∑ _a ∈ possibleConnectorCells P, B := by
      apply Finset.sum_le_sum
      intro a _
      cases b with
      | false =>
        exact (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ j,(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2,(Finset.mem_filter.mp hj).2⟩)).trans
          (load v a)
      | true =>
        exact (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ j,(Finset.mem_filter.mp hj).2,(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2⟩)).trans
          (load a v)
    _ = _ := by simp [possibleConnectorCells_card]

/-- If each ordered connector type is requested at most B times, at most
4QB endpoint incidences occur in the union of two active cells, including
the two incidences of a same-cell connector. -/
theorem connector_incidences_of_type_load (P : Partition n) (req : I × Bool → V n) (B : ℕ)
    (load : ∀ a b, connectorTypeLoad P req a b ≤ B) (i : I) :
    otherConnectorIncidences P req i ≤ 4*connectorCellCount P*B := by
  let s := Finset.univ.filter (fun z : I × Bool => z.1 ≠ i ∧ inConnectorCells P req i (req z))
  let target (c : Bool) := connectorCell P (req (i,c))
  let side (b c : Bool) := Finset.univ.filter (fun j : I => connectorCell P (req (j,b)) = target c)
  have bound (b : Bool) :
      (s.filter (fun z => z.2 = b)).card ≤ 2 * (connectorCellCount P*B) := by
    have inj : (s.filter (fun z => z.2 = b)).card ≤ (side b false ∪ side b true).card := by
      apply Finset.card_le_card_of_injOn (fun z => z.1)
      · rintro ⟨j,c⟩ hz
        obtain ⟨hz,hb⟩ := Finset.mem_filter.mp hz
        change c = b at hb
        subst c
        rcases (Finset.mem_filter.mp hz).2.2 with h|h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      · intro z hz w hw heq
        exact Prod.ext heq ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm)
    have h := inj.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (connectorEndpointCount P req B load (target false) b) (connectorEndpointCount P req B load (target true) b)))
    omega
  have m : (s : Set (I × Bool)).MapsTo Prod.snd (Finset.univ : Finset Bool) := fun _ _ => Finset.mem_univ _
  calc
    s.card = ∑ b : Bool, (s.filter (fun z => z.2 = b)).card := Finset.card_eq_sum_card_fiberwise m
    _ ≤ ∑ _b : Bool, 2*(connectorCellCount P*B) := Finset.sum_le_sum (fun b _ => bound b)
    _ = _ := by simp; ring

/-- A single global inequality of cubic order in the number of cells pays
the selection of every physical connector, uniformly in the number of
requested edges. Only the largest per-type multiplicity B enters. -/
theorem realize_bounded_connector_types {α : ℝ} {G J : SimpleGraph (V n)} {P : Partition n}
    (hG : Host α G) (hP : Admissible α G P) (F D : Finset (V n))
    (req : I × Bool → V n) (B : ℕ)
    (htype : ∀ i, G.Adj (req (i,false)) (req (i,true)) ∧ ¬ Internal P (req (i,false)) (req (i,true)))
    (load : ∀ a b, connectorTypeLoad P req a b ≤ B)
    (room : 2*(connectorCellCount P)^2 *
      (F.card+D.card+(connectorFaultEdges P J).card+4*connectorCellCount P*B) < n) :
    ∃ out : I × Bool ↪ V n,
      (∀ z, connectorCell P (out z) = connectorCell P (req z) ∧ out z ∉ F ∪ D) ∧
      ∀ i, GoodEdge G J F (out (i,false)) (out (i,true)) ∧ ¬ Internal P (out (i,false)) (out (i,true)) := by
  apply disjoint_surviving_connectors hG hP F D req htype
  intro i
  have hf := (Finset.card_filter_le (F ∪ D) (inConnectorCells P req i)).trans (Finset.card_union_le _ _)
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hf _)
    (connector_incidences_of_type_load P req B load i))).trans_lt room

end
end DenseVTSpanning
