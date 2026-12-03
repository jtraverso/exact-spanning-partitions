module

public import SL_VisitPartition
public import SL_RequestVisitOrders

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- The actual visits of a component whose local path belongs to block `b`.
The index used by the local linkage theorem retains its ordered pair of darts. -/
def visitBlockFiber {D B : Type*} (Q : List D) (group : D → B) (b : B) : Finset D :=
  Q.toFinset.filter (fun q => group q = b)

theorem mem_visitBlockFiber {D B : Type*} (Q : List D) (group : D → B) (b : B) (q : D) :
    q ∈ visitBlockFiber Q group b ↔ q ∈ Q ∧ group q = b := by
  simp [visitBlockFiber]

/-- Local spanning linkages are indexed only by the visits assigned to their
own block. Their physical vertex covers glue to a unique cover in the original
tour order. The sum of block sizes pays the exact order of each component. -/
theorem physicalPartition_of_block_visit_linkages {n k : ℕ}
    (G J : SimpleGraph (V n)) (F : Finset (V n)) (R : Request n k)
    (hsize : (∑ i, R.order i) + F.card = n)
    {B : Type*} [Fintype B] (block : V n → B)
    (A : Fin k → B → Finset (V n))
    (belongs : ∀ i b v, v ∈ A i b → block v = b)
    (dis : ∀ i j, i ≠ j → ∀ b, Disjoint (A i b) (A j b))
    (clean : ∀ i b, Disjoint (A i b) F)
    (card : ∀ i, (∑ b, (A i b).card) = R.order i)
    (D : Fin k → Type*) (enter leave : (i : Fin k) → D i → V n)
    (root : (i : Fin k) → D i) (tail : (i : Fin k) → List (D i))
    (simple : ∀ i, (root i :: tail i).Nodup)
    (real : ∀ i, ∀ e ∈ tail i, GoodEdge G J F (enter i e) (leave i e))
    (boundary : ∀ i, match R.ends i with
      | none => 3 ≤ R.order i ∧ GoodEdge G J F (enter i (root i)) (leave i (root i))
      | some (a,b) => 2 ≤ R.order i ∧ leave i (root i) = a ∧ enter i (root i) = b)
    (route : ∀ i b,
      let Q := dartVisitPairs (root i) (tail i) (root i)
      let group := fun q : D i × D i => block (leave i q.1)
      ∃ p : ↥(visitBlockFiber Q group b) → List (V n),
        (∀ j, (p j).IsChain (GoodEdge G J F) ∧ (p j).Nodup ∧
          (p j).head? = some (leave i j.val.1) ∧ (p j).getLast? = some (enter i j.val.2)) ∧
        (∀ j v, v ∈ p j → v ∈ A i b) ∧ (∀ v ∈ A i b, ∃! j, v ∈ p j)) :
    PhysicalPartition G J F R := by
  classical
  let Q (i : Fin k) := dartVisitPairs (root i) (tail i) (root i)
  let group (i : Fin k) (q : D i × D i) := block (leave i q.1)
  let K (i : Fin k) (b : B) := visitBlockFiber (Q i) (group i) b
  let p (i : Fin k) (b : B) : ↥(K i b) → List (V n) := (route i b).choose
  have props (i : Fin k) (b : B) := (route i b).choose_spec
  let index (i : Fin k) (q : D i × D i) (hq : q ∈ Q i) : ↥(K i (group i q)) :=
    ⟨q,(mem_visitBlockFiber _ _ _ _).mpr ⟨hq,rfl⟩⟩
  let piece (i : Fin k) (q : D i × D i) :=
    if hq : q ∈ Q i then p i (group i q) (index i q hq) else []
  have atVisit (i : Fin k) (b : B) (j : ↥(K i b)) : piece i j.val = p i b j := by
    rcases j with ⟨q,h⟩
    obtain ⟨hq,hb⟩ := (mem_visitBlockFiber _ _ _ _).mp h
    subst b
    simp [piece,hq,index]
  let layer (i : Fin k) := Finset.univ.biUnion (A i)
  have put (i : Fin k) (b : B) (v : V n) (hv : v ∈ A i b) : v ∈ layer i :=
    Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hv⟩
  have lcard (i : Fin k) : (layer i).card = R.order i := by
    change (Finset.univ.biUnion (A i)).card = _
    rw [Finset.card_biUnion]
    · exact card i
    · intro b _ c _ hbc
      apply Finset.disjoint_left.mpr
      intro v hb hc
      exact hbc ((belongs i b v hb).symm.trans (belongs i c v hc))
  have ldis (i j : Fin k) (hne : i ≠ j) : Disjoint (layer i) (layer j) := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hy
    have eq : b = c := (belongs i b v hb).symm.trans (belongs j c v hc)
    subst c
    exact Finset.disjoint_left.mp (dis i j hne b) hb hc
  have lclean (i : Fin k) : Disjoint (layer i) F := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (clean i b) hb hy
  have localSpec (i : Fin k) (q : D i × D i) (hq : q ∈ Q i) :
      (piece i q).head? = some (leave i q.1) ∧ (piece i q).getLast? = some (enter i q.2) ∧
      (piece i q).IsChain (GoodEdge G J F) ∧ (piece i q).Nodup ∧
      ∀ v ∈ piece i q, v ∈ A i (group i q) := by
    let j := index i q hq
    have he : piece i q = p i (group i q) j := atVisit _ _ j
    rw [he]
    obtain ⟨hc,hn,hs,ht⟩ := (props i (group i q)).1 j
    exact ⟨hs,ht,hc,hn,(props i (group i q)).2.1 j⟩
  have cover (i : Fin k) (v : V n) (hv : v ∈ layer i) :
      ∃! q, q ∈ Q i ∧ v ∈ piece i q := by
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j,hj,uj⟩ := (props i b).2.2 v hb
    obtain ⟨hm,_⟩ := (mem_visitBlockFiber _ _ _ _).mp j.property
    refine ⟨j.val,⟨hm,(atVisit i b j).symm ▸ hj⟩,?_⟩
    rintro q ⟨hq,hv'⟩
    have hmem := (localSpec i q hq).2.2.2.2 v hv'
    have eq : group i q = b := (belongs i _ v hmem).symm.trans (belongs i b v hb)
    let u : ↥(K i b) := ⟨q,(mem_visitBlockFiber _ _ _ _).mpr ⟨hq,eq⟩⟩
    have hu : v ∈ p i b u := by
      rw [← atVisit i b u]
      exact hv'
    exact congrArg Subtype.val (uj u hu)
  have inside (i : Fin k) (q : D i × D i) (hq : q ∈ Q i) (v : V n) (hv : v ∈ piece i q) :
      v ∈ layer i := put i _ v ((localSpec i q hq).2.2.2.2 v hv)
  have order (i : Fin k) := visit_partition_order (root i) (root i) (tail i) (simple i) (layer i)
    (piece i) (fun q hq => (localSpec i q hq).2.2.2.1) (inside i) (cover i)
  apply physicalPartition_of_dart_visits G J F R hsize layer ldis lclean D enter leave root tail piece real
  · intro i q hq
    obtain ⟨ha,hb,hc,hd,_⟩ := localSpec i q hq
    exact ⟨ha,hb,hc,hd,inside i q hq⟩
  · exact fun i => (order i).1
  · exact fun i => (order i).2.trans (lcard i)
  · exact boundary

end
end DenseVTSpanning
