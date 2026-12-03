module

public import SL_DisjointShortRoutes

@[expose] public section

namespace DenseVTSpanning

open scoped Classical

variable {I V : Type*}

/-- All physical vertices of a rung, including its two prescribed ends. -/
def rungVertices (a b : I → V) (body : I → List V) (i : I) : List V :=
  (a i :: body i) ++ [b i]

/-- Vertices encountered on the cycle. Each connecting path contributes
only its internal vertices because both its ends appear in rungs. -/
def rungCircuit (a b : I → V) (body conn : I → List V) (order : List I) : List V :=
  order.flatMap (fun i => rungVertices a b body i ++ conn i)

private theorem rung_join (R : V → V → Prop) (a b : I → V) (body conn : I → List V)
    (hr : ∀ i, (rungVertices a b body i).IsChain R)
    (i j : I) (hij : (b i :: (conn i ++ [a j])).IsChain R) :
    ((rungVertices a b body i ++ conn i) ++ [a j]).IsChain R := by
  have h := (List.isChain_split (R := R) (l₁ := a i :: body i)
    (c := b i) (l₂ := conn i ++ [a j])).2 ⟨hr i,hij⟩
  simpa only [rungVertices,List.append_assoc,List.cons_append,List.nil_append] using h

/-- Concatenation along a prescribed list of rung indices preserves every directed step. -/
theorem rung_circuit_chain (R : V → V → Prop) (a b : I → V) (body conn : I → List V)
    (hr : ∀ i, (rungVertices a b body i).IsChain R)
    (i last : I) (rest : List I)
    (hc : (i :: (rest ++ [last])).IsChain
      (fun p q => (b p :: (conn p ++ [a q])).IsChain R)) :
    (rungCircuit a b body conn (i :: rest) ++ [a last]).IsChain R := by
  induction rest generalizing i with
  | nil =>
    have hij : (b i :: (conn i ++ [a last])).IsChain R := List.isChain_pair.mp hc
    simpa [rungCircuit] using rung_join R a b body conn hr i last hij
  | cons j js ih =>
    obtain ⟨hij,hnext⟩ := List.isChain_cons_cons.mp hc
    have hseg := rung_join R a b body conn hr i j hij
    have htail := ih j hnext
    let suffix := (body j ++ [b j]) ++ conn j ++ rungCircuit a b body conn js ++ [a last]
    have hend : (a j :: suffix).IsChain R := by
      simpa only [rungCircuit,rungVertices,suffix,List.flatMap_cons,List.cons_append,
        List.append_assoc] using htail
    have h := (List.isChain_split (R := R) (l₁ := rungVertices a b body i ++ conn i)
      (c := a j) (l₂ := suffix)).2 ⟨hseg,hend⟩
    simpa only [rungCircuit,rungVertices,suffix,List.flatMap_cons,List.cons_append,
      List.append_assoc] using h

/-- Substituting a directed rung at each entry of a nonempty cyclic ordering,
and a directed connector between successive rungs, gives one simple physical
cycle on exactly the rung vertices and connector interiors. Rungs and
connectors may all have different lengths, including direct connector arcs. -/
theorem rung_cycle_of_disjoint_routes (R : V → V → Prop) (a b : I → V)
    (body conn : I → List V) (first : I) (rest : List I)
    (ho : (first :: rest).Nodup)
    (hr : ∀ i, (rungVertices a b body i).IsChain R)
    (hc : (first :: (rest ++ [first])).IsChain
      (fun i j => (b i :: (conn i ++ [a j])).IsChain R))
    (hnr : ∀ i, (rungVertices a b body i).Nodup) (hnc : ∀ i, (conn i).Nodup)
    (hrr : ∀ i j, i ≠ j → List.Disjoint (rungVertices a b body i) (rungVertices a b body j))
    (hcc : ∀ i j, i ≠ j → List.Disjoint (conn i) (conn j))
    (hrc : ∀ i j, List.Disjoint (rungVertices a b body i) (conn j)) :
    let C := rungCircuit a b body conn (first :: rest)
    C.head? = some (a first) ∧ C.Nodup ∧ (C ++ [a first]).IsChain R ∧
    ∃ p : Fin C.length ↪ V, (∀ j, p j = C.get j) ∧
      ∀ v, (∃ t, p t = v) ↔
        ∃ i ∈ first :: rest, v ∈ rungVertices a b body i ∨ v ∈ conn i := by
  let piece (i : I) := rungVertices a b body i ++ conn i
  let C := rungCircuit a b body conn (first :: rest)
  have hd (i j : I) (hij : i ≠ j) : List.Disjoint (piece i) (piece j) := by
    apply List.disjoint_left.mpr
    intro v hv hw
    rcases List.mem_append.mp hv with h₁ | h₁ <;> rcases List.mem_append.mp hw with h₂ | h₂
    · exact List.disjoint_left.mp (hrr i j hij) h₁ h₂
    · exact List.disjoint_left.mp (hrc i j) h₁ h₂
    · exact List.disjoint_left.mp (hrc j i) h₂ h₁
    · exact List.disjoint_left.mp (hcc i j hij) h₁ h₂
  have hnodup : C.Nodup := List.nodup_flatMap.mpr
    ⟨fun i _ => (hnr i).append (hnc i) (hrc i i),ho.imp (fun {i j} hij => hd i j hij)⟩
  have hfirst : C.head? = some (a first) := rfl
  refine ⟨hfirst,hnodup,rung_circuit_chain R a b body conn hr first first rest hc,
    ⟨C.get,hnodup.injective_get⟩,fun _ => rfl,?_⟩
  intro v
  change (∃ t, C.get t = v) ↔ _
  rw [← List.mem_iff_get]
  simp only [C,rungCircuit,List.mem_flatMap,List.mem_append]

/-- In a rectangular layer the short-route theorem supplies the connecting
paths. The resulting cycle contains every specified rung in the cyclic order
and meets the protected set precisely in the vertices of those rungs. -/
theorem rectangle_connects_rungs_to_cycle [Fintype I] [DecidableEq I] [DecidableEq V]
    (R : V → V → Prop) (A W T : Finset V) (a b : I → V)
    (body : I → List V) (next : I → I) (first : I) (rest : List I)
    (ho : (first :: rest).Nodup) (horder : (first :: (rest ++ [first])).IsChain
      (fun i j => next i = j))
    (hr : ∀ i, (rungVertices a b body i).IsChain R) (hnr : ∀ i, (rungVertices a b body i).Nodup)
    (hrr : ∀ i j, i ≠ j → List.Disjoint (rungVertices a b body i) (rungVertices a b body j))
    (hvertices : ∀ i, ∀ v ∈ rungVertices a b body i, v ∈ A \ W ∧ v ∈ T)
    (hne : ∀ i, b i ≠ a (next i))
    (g d τ : ℝ) (h : ℕ) (hm : 0 < A.card) (hd : 0 < d) (hg : 0 < g) (hgt : g ≤ τ)
    (hdt : d/2 ≤ τ)
    (hcost : ((W.card+T.card+Fintype.card I*(h+2) : ℕ) : ℝ) ≤ g*A.card/2)
    (hrect : TwoSidedRectangle R A A g d τ)
    (hout : ∀ i, 2*τ*A.card ≤ ((A.filter (R (b i))).card : ℝ))
    (hin : ∀ w ∈ A, 2*τ*A.card ≤ ((A.filter (fun u => R u w)).card : ℝ))
    (hlen : 2 < (h:ℝ)*g) (hq : (h:ℝ)+2 < d*A.card/2) :
    ∃ conn : I → List V,
      (∀ i, (conn i).length = h) ∧
      (∀ i, (b i :: (conn i ++ [a (next i)])).IsChain R) ∧
      let C := rungCircuit a b body conn (first :: rest)
      C.head? = some (a first) ∧ C.Nodup ∧ (C ++ [a first]).IsChain R ∧
      (∀ i ∈ first :: rest, ∀ v ∈ rungVertices a b body i, v ∈ C) ∧
      (∀ v ∈ C, v ∈ A \ W) ∧
      ∀ v ∈ C, v ∈ T → ∃ i ∈ first :: rest, v ∈ rungVertices a b body i := by
  classical
  have hstart (i : I) : b i ∈ A \ W ∧ b i ∈ T :=
    hvertices i _ (by simp [rungVertices])
  have hend (i : I) : a (next i) ∈ A \ W ∧ a (next i) ∈ T :=
    hvertices (next i) _ (by simp [rungVertices])
  obtain ⟨p,hp,hdis⟩ := disjoint_short_routes (fun _ _ => R) A W T b (fun i => a (next i))
    g d τ h hm hd hg hgt hdt hcost (fun _ _ => hrect) hout (fun _ _ => hin) hlen hq hstart hend hne
  let mid (j : Fin h) : Fin (h+2) := ⟨j.val+1,by omega⟩
  let conn (i : I) := List.ofFn (fun j : Fin h => p i (mid j))
  have hroute (i : I) :
      List.ofFn (fun j => p i j) = b i :: (conn i ++ [a (next i)]) := by
    calc
      _ = p i 0 :: List.ofFn (fun j : Fin (h+1) => p i j.succ) := List.ofFn_succ
      _ = _ := by
        rw [List.ofFn_succ' (fun j : Fin (h+1) => p i j.succ), List.concat_eq_append]
        exact congrArg₂ (fun x z : V => x :: (conn i ++ [z])) (hp i).2.1 (hp i).2.2.1
  have hpath (i : I) : (b i :: (conn i ++ [a (next i)])).IsChain R := by
    rw [← hroute i, List.isChain_iff_getElem]
    intro j hj
    have hj' : j+1 < h+2 := by simpa using hj
    simpa only [List.getElem_ofFn] using
      ((hp i).2.2.2.1 (⟨j,by omega⟩ : Fin (h+2)) ⟨j+1,hj'⟩ rfl)
  have hindex : Function.Injective mid := by
    intro j k hsame
    have he : j.val+1 = k.val+1 := congrArg Fin.val hsame
    exact Fin.ext (Nat.add_right_cancel he)
  have hnod (i : I) : (conn i).Nodup := by
    apply List.pairwise_ofFn.mpr
    intro j k hj
    exact fun he => (ne_of_lt hj) (hindex ((p i).injective he))
  have midprops (i : I) (j : Fin h) :
      p i (mid j) ∈ A \ W ∧ p i (mid j) ∉ T := by
    refine ⟨(hp i).1 _,?_⟩
    intro hT
    rcases (hp i).2.2.2.2 _ hT with h₁ | h₂
    · have e := (p i).injective (h₁.trans (hp i).2.1.symm)
      have en := congrArg Fin.val e
      change j.val+1=0 at en
      omega
    · have e := (p i).injective (h₂.trans (hp i).2.2.1.symm)
      have en := congrArg Fin.val e
      change j.val+1=h+1 at en
      omega
  have cmem {i : I} {v : V} (hv : v ∈ conn i) : ∃ j, p i (mid j) = v :=
    (List.mem_ofFn' _ _).mp hv
  have hdcc (i j : I) (hij : i ≠ j) : List.Disjoint (conn i) (conn j) := by
    apply List.disjoint_left.mpr
    intro v hv hw
    obtain ⟨u,hu⟩ := cmem hv
    obtain ⟨w,hw'⟩ := cmem hw
    have hT : v ∉ T := hu ▸ (midprops i u).2
    apply Finset.disjoint_left.mp (hdis i j hij)
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨mid u,Finset.mem_univ _,hu⟩,hT⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨mid w,Finset.mem_univ _,hw'⟩,hT⟩
  have hdrc (i j : I) : List.Disjoint (rungVertices a b body i) (conn j) := by
    apply List.disjoint_left.mpr
    intro v hv hw
    obtain ⟨w,rfl⟩ := cmem hw
    exact (midprops j w).2 (hvertices i _ hv).2
  have join : (first :: (rest ++ [first])).IsChain
      (fun i j => (b i :: (conn i ++ [a j])).IsChain R) := by
    apply List.IsChain.imp _ horder
    intro i j hij
    change next i = j at hij
    exact hij ▸ hpath i
  have hcyc := rung_cycle_of_disjoint_routes R a b body conn first rest ho hr join hnr hnod hrr hdcc hdrc
  obtain ⟨hfirst,hnd,hchain,_⟩ := hcyc
  refine ⟨conn,fun i => List.length_ofFn,hpath,hfirst,hnd,hchain,?_,?_,?_⟩
  · intro i hi v hv
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_append_left _ hv⟩
  · intro v hv
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp h with hr' | hc'
    · exact (hvertices i _ hr').1
    · obtain ⟨j,rfl⟩ := cmem hc'
      exact (midprops i j).1
  · intro v hv hT
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp h with hr' | hc'
    · exact ⟨i,hi,hr'⟩
    · obtain ⟨j,rfl⟩ := cmem hc'
      exact ((midprops i j).2 hT).elim

end DenseVTSpanning
