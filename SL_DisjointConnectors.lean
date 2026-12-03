module

public import SL_PhysicalConnector

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

variable {n : ℕ} {I : Type*} [Fintype I]

/-- The two cells of request i, counted only once when they coincide. -/
def inConnectorCells (P : Partition n) (requested : I × Bool → V n) (i : I) (u : V n) : Prop :=
  connectorCell P u = connectorCell P (requested (i,false)) ∨
    connectorCell P u = connectorCell P (requested (i,true))

/-- Number of endpoint incidences of *other* requests in the two active cells. -/
def otherConnectorIncidences (P : Partition n) (requested : I × Bool → V n) (i : I) : ℕ :=
  (Finset.univ.filter (fun z : I × Bool => z.1 ≠ i ∧ inConnectorCells P requested i (requested z))).card

/-- Simultaneously realize a multiset of specified noninternal edge types by
pairwise vertex-disjoint surviving edges. The estimate uses just the fixed
vertices and requested incidences in the two cells of the current edge.
Each noninternal faulty edge costs at most one additional vertex. -/
theorem disjoint_surviving_connectors {α : ℝ} {G J : SimpleGraph (V n)} {P : Partition n}
    (hG : Host α G) (hP : Admissible α G P) (F D : Finset (V n))
    (requested : I × Bool → V n)
    (htype : ∀ i, G.Adj (requested (i,false)) (requested (i,true)) ∧
      ¬ Internal P (requested (i,false)) (requested (i,true)))
    (hroom : ∀ i, 2*(connectorCellCount P)^2 *
      (((F ∪ D).filter (inConnectorCells P requested i)).card +
        (connectorFaultEdges P J).card + otherConnectorIncidences P requested i) < n) :
    ∃ out : I × Bool ↪ V n,
      (∀ z, connectorCell P (out z) = connectorCell P (requested z) ∧ out z ∉ F ∪ D) ∧
      ∀ i, GoodEdge G J F (out (i,false)) (out (i,true)) ∧ ¬ Internal P (out (i,false)) (out (i,true)) := by
  classical
  let R := inConnectorCells P requested
  let front := connectorFaultCover P J
  let Valid (s : Finset I) (f : I × Bool → V n) : Prop :=
    (Set.InjOn f {z | z.1 ∈ s}) ∧
    (∀ z : I × Bool, z.1 ∈ s → connectorCell P (f z) = connectorCell P (requested z) ∧ f z ∉ F ∪ D) ∧
    ∀ i ∈ s, GoodEdge G J F (f (i,false)) (f (i,true)) ∧ ¬ Internal P (f (i,false)) (f (i,true))
  have extend (s : Finset I) : ∃ f, Valid s f := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨requested,?_,?_,?_⟩
      · intro z hz
        exact False.elim ((Finset.notMem_empty _) hz)
      · intro z hz
        exact False.elim ((Finset.notMem_empty _) hz)
      · simp
    | @insert i s hi ih =>
      obtain ⟨f,hfinj,hfcell,hfedge⟩ := ih
      let ix := Finset.univ.filter (fun z : I × Bool => z.1 ∈ s ∧ R i (requested z))
      let seen := ix.image f
      let fixed := (F ∪ D).filter (R i)
      let W := fixed ∪ front ∪ seen
      have hind : ix ⊆ Finset.univ.filter (fun z : I × Bool => z.1 ≠ i ∧ R i (requested z)) := by
        intro z hz
        obtain ⟨hs,hr⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => hi (eq ▸ hs),hr⟩
      have hseen : seen.card ≤ otherConnectorIncidences P requested i :=
        Finset.card_image_le.trans (Finset.card_le_card hind)
      have hW : W.card ≤ fixed.card + (connectorFaultEdges P J).card + otherConnectorIncidences P requested i :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (connectorFaultCover_card P J) _)) hseen)
      obtain ⟨x,y,hxy,hx,hy,hxW,hyW⟩ := admissible_connector_avoids hG hP _ _ (htype i).1 W
        ((Nat.mul_le_mul_left _ hW).trans_lt (hroom i))
      have hxR : R i x := Or.inl hx
      have hyR : R i y := Or.inr hy
      have avoid (v : V n) (hvW : v ∉ W) (hvR : R i v) : v ∉ F ∪ D ∧ v ∉ front ∧
          ∀ z : I × Bool, z.1 ∈ s → v ≠ f z := by
        refine ⟨fun hv => hvW (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hvR⟩))),
          fun hv => hvW (Finset.mem_union_left _ (Finset.mem_union_right _ hv)),?_⟩
        intro z hzs eq
        have hR : R i (requested z) := by
          change connectorCell P _ = _ ∨ connectorCell P _ = _ at hvR ⊢
          rwa [eq,(hfcell z hzs).1] at hvR
        apply hvW
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzs,hR⟩,eq.symm⟩)
      obtain ⟨hxD,hxJ,hxo⟩ := avoid x hxW hxR
      obtain ⟨hyD,hyJ,hyo⟩ := avoid y hyW hyR
      have hni : ¬ Internal P x y := fun h => (htype i).2 ((connectorCell_internal P hx hy).mp h)
      have hgood : GoodEdge G J F x y :=
        ⟨fun h => hxD (Finset.mem_union_left _ h),fun h => hyD (Finset.mem_union_left _ h),
          hxy,connectorFaultCover_blocks P J hni hxJ hyJ⟩
      let g (z : I × Bool) := if z.1=i then (if z.2 then y else x) else f z
      have old (z : I × Bool) (hz : z.1 ∈ s) : g z = f z :=
        if_neg (show z.1 ≠ i from fun eq => hi (eq ▸ hz))
      have fresh (b : Bool) (z : I × Bool) (hz : z.1 ∈ s) : g (i,b) ≠ g z := by
        rw [old z hz]
        cases b with
        | false => simpa [g] using hxo z hz
        | true => simpa [g] using hyo z hz
      refine ⟨g,?_,?_,?_⟩
      · rintro ⟨j,b⟩ hj ⟨k,c⟩ hk eq
        rcases Finset.mem_insert.mp hj with hj|hj <;> rcases Finset.mem_insert.mp hk with hk|hk
        · change j = i at hj
          change k = i at hk
          subst j
          subst k
          cases b <;> cases c <;> simp_all [g, hxy.ne, Ne.symm hxy.ne]
        · change j = i at hj
          subst j
          exact False.elim (fresh b _ hk eq)
        · change k = i at hk
          subst k
          exact False.elim (fresh c _ hj eq.symm)
        · rw [old _ hj,old _ hk] at eq
          exact hfinj hj hk eq
      · rintro ⟨j,b⟩ hj
        rcases Finset.mem_insert.mp hj with hj|hj
        · change j = i at hj
          subst j
          cases b with
          | false => simpa [g] using And.intro hx hxD
          | true => simpa [g] using And.intro hy hyD
        · rw [old _ hj]
          exact hfcell _ hj
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simpa [g] using And.intro hgood hni
        · rw [old (j,false) hj,old (j,true) hj]
          exact hfedge j hj
  obtain ⟨f,hf,hcell,hgood⟩ := extend Finset.univ
  refine ⟨⟨f,fun z w h => hf (Finset.mem_univ z.1) (Finset.mem_univ w.1) h⟩,
    fun z => hcell z (Finset.mem_univ _),fun i => hgood i (Finset.mem_univ _)⟩

end
end DenseVTSpanning
