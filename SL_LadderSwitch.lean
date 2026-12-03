module

public import SL_RungCycle

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {h : ℕ}

/-- Before absorption the last rung is a single edge. After absorption the
external path occupies the first rung and every ordinary body moves one slot. -/
def ordinaryLadderBodies (B : Fin h → List V) : Fin (h+1) → List V :=
  Fin.lastCases [] B

def switchedLadderBodies (B : Fin h → List V) (external : List V) :
    Fin (h+1) → List V := Fin.cases external B

private theorem circuit_count (a b : Fin (h+1) → V) (body conn : Fin (h+1) → List V)
    (order : List (Fin (h+1))) (horder : order.Perm (List.finRange (h+1))) (v : V) :
    (rungCircuit a b body conn order).count v =
      (∑ i, (([a i] : List V).count v + ([b i] : List V).count v + (conn i).count v)) +
      ∑ i, (body i).count v := by
  let piece (i : Fin (h+1)) := rungVertices a b body i ++ conn i
  have unfold_count (L : List (Fin (h+1))) :
      (L.flatMap piece).count v = (L.map (fun i => (piece i).count v)).sum := by
    induction L with
    | nil => simp
    | cons i L ih => simp [List.flatMap_cons, List.count_append, ih]
  change (order.flatMap piece).count v = _
  rw [unfold_count, (horder.map (fun i => (piece i).count v)).sum_eq, ← Fin.sum_univ_def,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ((([a i] ++ body i ++ [b i]) ++ conn i).count v) = _
  simp only [List.count_append]
  omega

/-- The absorption changes the multiplicity of each actual vertex by exactly
its multiplicity on the external path, even for an arbitrary cyclic rung order. -/
theorem ladder_switch_vertex_permutation (a b : Fin (h+1) → V) (B : Fin h → List V)
    (external : List V) (conn : Fin (h+1) → List V) (order : List (Fin (h+1)))
    (horder : order.Perm (List.finRange (h+1))) :
    (rungCircuit a b (switchedLadderBodies B external) conn order).Perm
      (rungCircuit a b (ordinaryLadderBodies B) conn order ++ external) := by
  apply List.perm_iff_count.mpr
  intro v
  rw [List.count_append, circuit_count _ _ _ _ _ horder, circuit_count _ _ _ _ _ horder]
  have old : (∑ i : Fin (h+1), ((ordinaryLadderBodies B) i).count v) =
      ∑ i : Fin h, (B i).count v := by
    rw [Fin.sum_univ_castSucc]
    simp [ordinaryLadderBodies]
  have new : (∑ i : Fin (h+1), ((switchedLadderBodies B external) i).count v) =
      external.count v + ∑ i : Fin h, (B i).count v := by
    rw [Fin.sum_univ_succ]
    simp [switchedLadderBodies, Nat.add_comm]
  rw [old,new]
  omega

private theorem wrap_path (R : V → V → Prop) {a u v b : V} {M : List V}
    (hau : R a u) (hm : (u :: (M ++ [v])).IsChain R) (hvb : R v b) :
    (a :: ((u :: (M ++ [v])) ++ [b])).IsChain R := by
  have h := (List.isChain_split (R := R) (l₁ := u :: M) (c := v) (l₂ := [b])).mpr
    ⟨by simpa using hm, List.isChain_pair.mpr hvb⟩
  exact List.isChain_cons_cons.mpr ⟨hau, by
    change (u :: ((M ++ [v]) ++ [b])).IsChain R
    simpa only [List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using h⟩

/-- Physical spine incidences and the odd directed paths build both sets of
rungs on the very same endpoints. The external path enters at u and leaves at v. -/
theorem ladder_rung_paths (R : V → V → Prop) (a b : Fin (h+1) → V)
    (l r : Fin h → V) (mid : Fin h → List V) (u v : V) (inside : List V)
    (hpath : ∀ i, (l i :: (mid i ++ [r i])).IsChain R)
    (hleft : ∀ i : Fin h, R (a i.castSucc) (l i) ∧ R (a i.succ) (l i))
    (hright : ∀ i : Fin h, R (r i) (b i.castSucc) ∧ R (r i) (b i.succ))
    (hend : R (a (Fin.last h)) (b (Fin.last h))) (hentry : R (a 0) u)
    (hext : (u :: (inside ++ [v])).IsChain R) (hexit : R v (b 0)) :
    let B := fun i => l i :: (mid i ++ [r i])
    let E := u :: (inside ++ [v])
    (∀ i, (rungVertices a b (ordinaryLadderBodies B) i).IsChain R) ∧
      ∀ i, (rungVertices a b (switchedLadderBodies B E) i).IsChain R := by
  dsimp only
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [rungVertices,ordinaryLadderBodies] using hend
    · simpa [rungVertices,ordinaryLadderBodies] using
        wrap_path R (hleft j).1 (hpath j) (hright j).1
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [rungVertices,switchedLadderBodies] using wrap_path R hentry hext hexit
    · simpa [rungVertices,switchedLadderBodies] using
        wrap_path R (hleft j).2 (hpath j) (hright j).2

/-- Keeping the connectors in their original cyclic order, a physical ladder
switch absorbs an external path disjoint from the old simple cycle. The output
is one simple directed cycle and visits precisely the union of their vertices. -/
theorem ladder_switch_spanning_cycle (R : V → V → Prop) (a b : Fin (h+1) → V)
    (B : Fin h → List V) (E : List V) (conn : Fin (h+1) → List V)
    (first : Fin (h+1)) (rest : List (Fin (h+1)))
    (horder : (first :: rest).Perm (List.finRange (h+1)))
    (hr : ∀ i, (rungVertices a b (switchedLadderBodies B E) i).IsChain R)
    (hc : (first :: (rest ++ [first])).IsChain
      (fun i j => (b i :: (conn i ++ [a j])).IsChain R))
    (hold : (rungCircuit a b (ordinaryLadderBodies B) conn (first :: rest)).Nodup)
    (hfresh : E.Nodup)
    (hdis : List.Disjoint (rungCircuit a b (ordinaryLadderBodies B) conn (first :: rest)) E) :
    let before := rungCircuit a b (ordinaryLadderBodies B) conn (first :: rest)
    let after := rungCircuit a b (switchedLadderBodies B E) conn (first :: rest)
    (after ++ [a first]).IsChain R ∧ after.Nodup ∧
      ∀ z, z ∈ after ↔ z ∈ before ∨ z ∈ E := by
  have hp := ladder_switch_vertex_permutation a b B E conn _ horder
  refine ⟨rung_circuit_chain R a b _ conn hr first first rest hc, ?_, ?_⟩
  · exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hold,hfresh,by rintro z hz _ hw rfl; exact (List.disjoint_left.mp hdis) hz hw⟩)
  · intro z
    exact hp.mem_iff.trans List.mem_append


/-- All chosen ladders may be switched at once, in an arbitrary cyclic order
of all rungs. Unchosen ladders retain their ordinary bodies. The full external
path list records multiplicity even before disjointness is imposed. -/
theorem simultaneous_ladder_switch {P : Type*} (R : V → V → Prop)
    (a b : P × Fin (h+1) → V) (B : P → Fin h → List V) (active : P → Bool)
    (E : P → List V) (conn : P × Fin (h+1) → List V)
    (ladders : List P) (first : P × Fin (h+1)) (rest : List (P × Fin (h+1)))
    (horder : (first :: rest).Perm
      (ladders.flatMap (fun c => (List.finRange (h+1)).map (Prod.mk c)))) :
    let ordinary := fun i : P × Fin (h+1) => ordinaryLadderBodies (B i.1) i.2
    let alt := fun i : P × Fin (h+1) =>
      if active i.1 then switchedLadderBodies (B i.1) (E i.1) i.2 else ordinary i
    let added := ladders.flatMap (fun c => if active c then E c else [])
    let before := rungCircuit a b ordinary conn (first :: rest)
    let after := rungCircuit a b alt conn (first :: rest)
    after.Perm (before ++ added) ∧
      ((∀ i, (rungVertices a b alt i).IsChain R) →
       (first :: (rest ++ [first])).IsChain (fun i j => (b i :: (conn i ++ [a j])).IsChain R) →
       before.Nodup → added.Nodup → List.Disjoint before added →
         (after ++ [a first]).IsChain R ∧ after.Nodup ∧
           ∀ v, v ∈ after ↔ v ∈ before ∨ v ∈ added) := by
  dsimp only
  let old (i : P × Fin (h+1)) := ordinaryLadderBodies (B i.1) i.2
  let alt (i : P × Fin (h+1)) :=
    if active i.1 then switchedLadderBodies (B i.1) (E i.1) i.2 else old i
  let use (c : P) := if active c then E c else []
  let group (body : P × Fin (h+1) → List V) (c : P) := rungCircuit
    (fun i => a (c,i)) (fun i => b (c,i)) (fun i => body (c,i)) (fun i => conn (c,i)) (List.finRange (h+1))
  have regroup (body : P × Fin (h+1) → List V) (F : List P) :
      rungCircuit a b body conn (F.flatMap (fun c => (List.finRange (h+1)).map (Prod.mk c))) =
      F.flatMap (group body) := by
    unfold rungCircuit
    induction F with
    | nil => rfl
    | cons c F ih =>
      simp only [List.flatMap_cons,List.flatMap_append,List.flatMap_map,ih]
      rfl
  have ord (body : P × Fin (h+1) → List V) :
      (rungCircuit a b body conn (first :: rest)).Perm (ladders.flatMap (group body)) := by
    rw [← regroup]
    exact horder.flatMap_right _
  have hg (c : P) : (group alt c).Perm (group old c ++ use c) := by
    cases hc : active c with
    | false => simp [old, alt, use, group, hc]
    | true =>
      simpa only [old,alt,use,group,hc,if_true] using
        ladder_switch_vertex_permutation (fun i => a (c,i)) (fun i => b (c,i)) (B c) (E c)
          (fun i => conn (c,i)) (List.finRange (h+1)) (List.Perm.refl _)
  have hp := (ord alt).trans ((List.Perm.flatMap_left ladders (fun c _ => hg c)).trans
    ((List.flatMap_append_perm ladders (group old) use).symm.trans
      ((ord old).symm.append_right (ladders.flatMap use))))
  refine ⟨hp, ?_⟩
  intro hr hc ho he hd
  refine ⟨rung_circuit_chain R a b alt conn hr first first rest hc, ?_, ?_⟩
  · exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨ho,he,by rintro z hz _ hw rfl; exact (List.disjoint_left.mp hd) hz hw⟩)
  · intro v
    exact hp.mem_iff.trans List.mem_append

end
end DenseVTSpanning
