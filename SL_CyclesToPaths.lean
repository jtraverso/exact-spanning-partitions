module

public import SL_RequestEndLists
public import SL_AuxiliaryClosingEdges

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- Open every requested cycle at its own surviving core edge. The resulting
request consists entirely of paths, has the same orders and fault budget, and
every physical solution closes back to a solution of the original request. -/
theorem mixed_request_to_paths {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hP : Admissible α G P) (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hL3 : 3 ≤ L) (hε : ε ≤ α^3/10000000)
    (hL : 10000000/α^6 ≤ (L:ℝ)) :
    ∃ Q : Request n t, Q.order = R.order ∧ (∀ i, ∃ a b, Q.ends i = some (a,b)) ∧
      Compatible G F L Q ∧ (PhysicalPartition G J F Q → PhysicalPartition G J F R) := by
  classical
  obtain ⟨out,avoid,closing⟩ := request_auxiliary_closing_edges hP hR hb ha ha1 hε hL
  let pair (i : Fin t) : V n × V n :=
    if h : R.ends i = none then (out (⟨i,h⟩,true),out (⟨i,h⟩,false))
    else (R.ends i).get (Option.isSome_iff_ne_none.mpr h)
  let Q : Request n t := ⟨R.order,fun i => some (pair i)⟩
  have newPair (i) (h : R.ends i = none) :
      pair i = (out (⟨i,h⟩,true),out (⟨i,h⟩,false)) := by simp [pair,h]
  have oldPair (i) {a b} (h : R.ends i = some (a,b)) :
      pair i = (a,b) := by simp [pair,h]
  have ident (i) : requestEndList Q i = [(pair i).1,(pair i).2] := rfl
  obtain ⟨single,distinct,orig⟩ := request_end_lists_spec hR
  have classify (i v) (hv : v ∈ requestEndList Q i) :
      v ∈ requestEndList R i ∨ ∃ (h : R.ends i = none) (c : Bool), out (⟨i,h⟩,c) = v := by
    by_cases he : R.ends i = none
    · right
      rw [ident,newPair i he] at hv
      rcases (List.mem_cons.mp hv) with eq | rest
      · exact ⟨he,true,eq.symm⟩
      · exact ⟨he,false,(List.mem_singleton.mp rest).symm⟩
    · have existsPair : ∃ p, R.ends i = some p := by
        cases h : R.ends i with
        | none => exact (he h).elim
        | some p => exact ⟨p,rfl⟩
      obtain ⟨⟨a,b⟩,hab⟩ := existsPair
      left
      rw [ident,oldPair i hab] at hv
      simpa only [requestEndList,hab] using hv
  have nd (i) : (requestEndList Q i).Nodup := by
    cases he : R.ends i with
    | none =>
      have ne : out (⟨i,he⟩,true) ≠ out (⟨i,he⟩,false) :=
        fun eq => Bool.noConfusion (congrArg Prod.snd (out.injective eq))
      simp [ident,newPair i he,ne]
    | some ab =>
      obtain ⟨a,b⟩ := ab
      rw [ident,oldPair i he]
      simpa only [requestEndList,he] using single i
  have dis (i j) (hij : i ≠ j) (v) (hi : v ∈ requestEndList Q i) (hj : v ∈ requestEndList Q j) : False := by
    rcases classify i v hi with ho|⟨hei,ci,ei⟩ <;> rcases classify j v hj with ho'|⟨hej,cj,ej⟩
    · exact Finset.disjoint_left.mp (distinct i j hij) (List.mem_toFinset.mpr ho) (List.mem_toFinset.mpr ho')
    · exact avoid (⟨j,hej⟩,cj) (Finset.mem_union_right _ (List.mem_toFinset.mpr (by simpa only [ej] using (orig i v ho).1)))
    · exact avoid (⟨i,hei⟩,ci) (Finset.mem_union_right _ (List.mem_toFinset.mpr (by simpa only [ei] using (orig j v ho').1)))
    · exact hij (congrArg (fun w : ({i : Fin t // R.ends i = none} × Bool) => w.1.val)
        (out.injective (ei.trans ej.symm)))
  have qnd : (Terminals Q).Nodup := by
    rw [← request_lists_flat,List.nodup_flatMap]
    exact ⟨fun i _ => nd i,List.pairwise_ofFn.mpr (fun i j h v hi hj => dis i j (ne_of_lt h) v hi hj)⟩
  have qfree : ∀ v ∈ Terminals Q, v ∉ F := by
    intro v hv
    rw [← request_lists_flat] at hv
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hv
    rcases classify i v hi with ho|⟨he,c,rfl⟩
    · exact (orig i v ho).2
    · exact fun hf => avoid _ (Finset.mem_union_left _ hf)
  refine ⟨Q,rfl,fun i => ⟨_,_,rfl⟩,⟨hR.1,hR.2.1,hR.2.2.1,qnd,qfree,?_⟩,?_⟩
  · intro s proper
    obtain ⟨par,bal⟩ := hR.2.2.2.2.2 s proper
    have step (i) : (R.order i % 2 = 0 ↔ s (pair i).1 ≠ s (pair i).2) ∧
        EndpointSign Q s i = EndpointSign R s i := by
      cases he : R.ends i with
      | none =>
        have even : R.order i % 2 = 0 := by simpa only [he] using par i
        let j : {i : Fin t // R.ends i = none} := ⟨i,he⟩
        have diff := proper _ _ (closing j).1.2.2.1
        refine ⟨?_,?_⟩
        · rw [newPair i he]
          exact ⟨fun _ => Ne.symm diff,fun _ => even⟩
        · change Sign (s (pair i).1) + Sign (s (pair i).2) = _
          rw [newPair i he]
          change Sign (s (out (j,true))) + Sign (s (out (j,false))) = _
          cases hf : s (out (j,false)) <;> cases ht : s (out (j,true)) <;>
            simp [hf,ht,EndpointSign,he,Sign] at diff ⊢
      | some ab =>
        obtain ⟨a,b⟩ := ab
        constructor
        · simpa only [oldPair i he,he] using par i
        · simp only [EndpointSign,Q,oldPair i he,he]
    exact ⟨fun i => (step i).1,(Finset.sum_congr rfl (fun i _ => (step i).2)).trans bal⟩
  · rintro ⟨W,inj,cover,edges,ends⟩
    refine ⟨W,inj,cover,edges,?_⟩
    intro i
    have lastFirst := ends i
    change 2 ≤ R.order i ∧
      (∀ u : Fin (R.order i), u.val = 0 → W i u = (pair i).1) ∧
      (∀ v : Fin (R.order i), v.val + 1 = R.order i → W i v = (pair i).2) at lastFirst
    cases he : R.ends i with
    | none =>
      refine ⟨hL3.trans (hR.2.1 i),?_⟩
      intro u v hu hv
      rw [lastFirst.2.2 u hu,lastFirst.2.1 v hv,newPair i he]
      exact (closing ⟨i,he⟩).1
    | some p =>
      obtain ⟨a,b⟩ := p
      simpa only [oldPair i he] using lastFirst

/-- At the manuscript's scales the host-level routing obligation is equivalent
to its restriction to requests having two prescribed endpoints on every row. -/
theorem routesAt_iff_all_paths {n L : ℕ} {α ε : ℝ}
    {G : SimpleGraph (V n)} {P : Partition n}
    (hP : Admissible α G P) (ha : 0 < α) (ha1 : α ≤ 1) (hL3 : 3 ≤ L)
    (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ)) :
    RoutesAt ε L G P ↔
      ∀ (F : Finset (V n)) (J : SimpleGraph (V n)), Budget ε P G F J 0 →
        ∀ (t : ℕ) (R : Request n t), Compatible G F L R →
        (∀ i, ∃ a b, R.ends i = some (a,b)) → PhysicalPartition G J F R := by
  constructor
  · intro solve F J hb t R hr _
    exact solve F J hb t R hr
  · intro solve F J hb t R hr
    obtain ⟨Q,_,paths,compat,restore⟩ := mixed_request_to_paths hP hr hb ha ha1 hL3 hε hL
    exact restore (solve F J hb t Q compat paths)

end
end DenseVTSpanning
