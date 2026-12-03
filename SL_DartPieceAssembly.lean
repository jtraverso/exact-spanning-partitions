module

public import SL_CircuitAssembly

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Consecutive visits between oriented connectors, including the return
to a designated final dart. -/
def dartVisitPairs {D : Type*} (d : D) : List D → D → List (D × D)
  | [], z => [(d,z)]
  | e::es, z => (d,e) :: dartVisitPairs e es z

/-- A local path starts at the exit of one dart and ends at the entry
of its successor. Precisely the intervening darts pay the physical edges. -/
theorem dart_visit_boundaries {D U : Type*} (edge : U → U → Prop) (enter leave : D → U)
    (piece : D × D → List U) (d z : D) (mid : List D)
    (ends : ∀ q ∈ dartVisitPairs d mid z,
      (piece q).head? = some (leave q.1) ∧ (piece q).getLast? = some (enter q.2))
    (real : ∀ e ∈ mid, edge (enter e) (leave e)) :
    let P := (dartVisitPairs d mid z).map piece
    [] ∉ P ∧ P.IsChain (fun p q => ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, edge x y) ∧
      (∃ p ps, P = p :: ps ∧ p.head? = some (leave d)) ∧
      (∃ ps p, P = ps ++ [p] ∧ p.getLast? = some (enter z)) := by
  induction mid generalizing d with
  | nil =>
    have hh := ends (d,z) (by simp [dartVisitPairs])
    have ne : piece (d,z) ≠ [] := by intro he; simp [he] at hh
    exact ⟨by simpa [dartVisitPairs] using Ne.symm ne,List.isChain_singleton _,
      ⟨piece (d,z),[],rfl,hh.1⟩,⟨[],piece (d,z),rfl,hh.2⟩⟩
  | cons e es ih =>
    let a := piece (d,e)
    let A := (dartVisitPairs e es z).map piece
    have hh := ends (d,e) (by simp [dartVisitPairs])
    obtain ⟨hno,hchain,⟨p,ps,hfirst,hhead⟩,⟨qs,q,hlast,hend⟩⟩ :=
      ih e (fun u hu => ends u (List.mem_cons_of_mem _ hu))
        (fun c hc => real c (List.mem_cons_of_mem _ hc))
    change A = p :: ps at hfirst
    change A = qs ++ [q] at hlast
    change [] ∉ a :: A ∧ (a :: A).IsChain _ ∧
      (∃ f fs, a :: A = f :: fs ∧ f.head? = _) ∧
      (∃ ls l, a :: A = ls ++ [l] ∧ l.getLast? = _)
    refine ⟨?_,?_,⟨a,A,rfl,hh.1⟩,⟨a::qs,q,congrArg (List.cons a) hlast,hend⟩⟩
    · intro h
      rcases List.mem_cons.mp h with he|he
      · have ha : a.head? = some (leave d) := hh.1
        rw [←he] at ha
        cases ha
      · exact hno he
    · rw [hfirst]
      apply List.isChain_cons_cons.mpr
      refine ⟨?_,hfirst ▸ hchain⟩
      intro x hx y hy
      have hx' : enter e = x := by
        change x ∈ (piece (d,e)).getLast? at hx
        simpa only [hh.2,Option.mem_some_iff] using hx
      have hy' : leave e = y := by simpa only [hhead,Option.mem_some_iff] using hy
      exact hx' ▸ hy' ▸ real e (List.mem_cons_self ..)

/-- The actual surviving connector edges and the local path families on
the consecutive visits of each Euler tour give the frozen partition. The
root of a path tour may be a virtual edge. Only a cycle uses it as an edge. -/
theorem physicalPartition_of_dart_visits {n k : ℕ}
    (G J : SimpleGraph (V n)) (F : Finset (V n)) (R : Request n k)
    (hsize : (∑ i, R.order i) + F.card = n)
    (layer : Fin k → Finset (V n)) (hdis : ∀ i j, i ≠ j → Disjoint (layer i) (layer j))
    (hclean : ∀ i, Disjoint (layer i) F)
    (D : Fin k → Type*) (enter leave : (i : Fin k) → D i → V n)
    (root : (i : Fin k) → D i) (tail : (i : Fin k) → List (D i))
    (piece : (i : Fin k) → D i × D i → List (V n))
    (real : ∀ i, ∀ e ∈ tail i, GoodEdge G J F (enter i e) (leave i e))
    (localRoute : ∀ i, ∀ q ∈ dartVisitPairs (root i) (tail i) (root i),
      (piece i q).head? = some (leave i q.1) ∧ (piece i q).getLast? = some (enter i q.2) ∧
      (piece i q).IsChain (GoodEdge G J F) ∧ (piece i q).Nodup ∧ ∀ v ∈ piece i q, v ∈ layer i)
    (sep : ∀ i, (dartVisitPairs (root i) (tail i) (root i)).Pairwise
      (fun p q => List.Disjoint (piece i p) (piece i q)))
    (quota : ∀ i, ((dartVisitPairs (root i) (tail i) (root i)).map
      (fun q => (piece i q).length)).sum = R.order i)
    (boundary : ∀ i, match R.ends i with
      | none => 3 ≤ R.order i ∧ GoodEdge G J F (enter i (root i)) (leave i (root i))
      | some (a,b) => 2 ≤ R.order i ∧ leave i (root i) = a ∧ enter i (root i) = b) :
    PhysicalPartition G J F R := by
  let P (i : Fin k) := (dartVisitPairs (root i) (tail i) (root i)).map (piece i)
  have data (i) := dart_visit_boundaries (GoodEdge G J F) (enter i) (leave i) (piece i)
    (root i) (root i) (tail i) (fun q hq => ⟨(localRoute i q hq).1,(localRoute i q hq).2.1⟩)
    (real i)
  apply physicalPartition_of_ordered_local_paths G J F R hsize layer hdis hclean P
    (fun i => leave i (root i)) (fun i => enter i (root i)) (fun i => (data i).1)
  · intro i p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (localRoute i q hq).2.2
  · intro i
    exact List.pairwise_map.mpr (sep i)
  · exact fun i => (data i).2.1
  · intro i
    simpa [P,List.map_map,Function.comp_def] using quota i
  · exact fun i => (data i).2.2.1
  · exact fun i => (data i).2.2.2
  · exact boundary

end
end DenseVTSpanning
