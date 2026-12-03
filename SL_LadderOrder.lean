module

public import SL_LadderEndpoints
public import Mathlib.GroupTheory.Perm.List

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- A pair reservoir with no repeated physical ends is an injection on both
the pair index and its choice of end. -/
def ladderEndMap {V : Type*} (L : List (V × V)) (z : Fin L.length × Bool) : V :=
  if z.2 then (L.get z.1).2 else (L.get z.1).1

theorem ladderEndMap_injective {V : Type*} (L : List (V × V)) (hL : (ladderEndpoints L).Nodup) :
    Function.Injective (ladderEndMap L) := by
  induction L with
  | nil => intro x; exact Fin.elim0 x.1
  | cons p t ih =>
    change (p.1 :: p.2 :: ladderEndpoints t).Nodup at hL
    have h₁ := List.nodup_cons.mp hL
    have h₂ := List.nodup_cons.mp h₁.2
    have hp : p.1 ≠ p.2 ∧ p.1 ∉ ladderEndpoints t := by simpa using h₁.1
    have mem (i : Fin t.length) (s : Bool) : ladderEndMap t (i,s) ∈ ladderEndpoints t := by
      have h := List.get_mem t i
      apply List.mem_flatMap.mpr
      exact ⟨t.get i,h,by cases s <;> simp [ladderEndMap]⟩
    intro ⟨i,s⟩ ⟨j,r⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => cases s <;> cases r <;> simp [ladderEndMap,hp.1,hp.1.symm]
      | succ v =>
        intro he
        cases s
        · change p.1 = ladderEndMap t (v,r) at he
          exact (hp.2 (he.symm ▸ mem v r)).elim
        · change p.2 = ladderEndMap t (v,r) at he
          exact (h₂.1 (he.symm ▸ mem v r)).elim
    | succ u =>
      induction j using Fin.cases with
      | zero =>
        intro he
        cases r
        · change ladderEndMap t (u,s) = p.1 at he
          exact (hp.2 (he ▸ mem u s)).elim
        · change ladderEndMap t (u,s) = p.2 at he
          exact (h₂.1 (he ▸ mem u s)).elim
      | succ v =>
        intro he
        have hu : (u,s) = (v,r) := ih h₂.2 he
        exact congrArg (fun z : Fin t.length × Bool => (z.1.succ,z.2)) hu

/-- A nodup ordering, closed at its first entry, follows its physical
successor permutation at every adjacent pair, including the last transition. -/
theorem list_cyclic_successors {I : Type*} [DecidableEq I] (i : I) (rest : List I)
    (hn : (i::rest).Nodup) :
    (i :: (rest ++ [i])).IsChain (fun u v => (i::rest).formPerm u = v) := by
  let L := i :: rest
  change (L ++ [i]).IsChain _
  rw [List.isChain_iff_getElem]
  intro j hj
  have hle : j < L.length := by simpa using hj
  by_cases hlt : j+1 < L.length
  · rw [List.getElem_append_left hle,List.getElem_append_left hlt]
    simpa only [Nat.mod_eq_of_lt hlt] using List.formPerm_apply_getElem L hn j hle
  · have hlast : j = rest.length := by dsimp [L] at hle hlt; omega
    subst j
    rw [List.getElem_append_left hle,List.getElem_append_right (by simp [L])]
    simpa [L] using List.formPerm_apply_getElem_length i rest


/-- List every rung of every ladder once, with a cyclic successor on the
indices. The length formula charges all connecting paths exactly once. -/
theorem ladder_cyclic_order {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (k : ℕ) :
    ∃ (ladders : List I) (first : I × Fin (k+1)) (rest : List (I × Fin (k+1))),
      ladders.Nodup ∧ (∀ i, i ∈ ladders) ∧
      first :: rest = ladders.flatMap (fun c => (List.finRange (k+1)).map (Prod.mk c)) ∧
      (first::rest).Nodup ∧ (first::rest).length = Fintype.card I*(k+1) ∧
      (first :: (rest ++ [first])).IsChain (fun i j => (first::rest).formPerm i = j) := by
  classical
  let L := (Finset.univ : Finset I).toList
  let f := fun c : I => (List.finRange (k+1)).map (Prod.mk c)
  have hL : L.Nodup := Finset.nodup_toList _
  have all (i : I) : i ∈ L := by simp [L]
  have len (K : List I) : (K.flatMap f).length = K.length*(k+1) := by
    induction K with
    | nil => simp
    | cons i t ih => simp [List.flatMap_cons, f, ih, Nat.succ_mul,Nat.add_comm]
  have nodup : (L.flatMap f).Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (List.nodup_finRange _).map (fun x y h => congrArg Prod.snd h)
    · apply hL.imp
      intro i j hne
      apply List.disjoint_left.mpr
      intro y hy hj
      obtain ⟨a,_,ha⟩ := List.mem_map.mp hy
      obtain ⟨b,_,hb⟩ := List.mem_map.mp hj
      exact hne (congrArg Prod.fst (ha.trans hb.symm))
  have llen : L.length = Fintype.card I := by simp [L]
  have hp : 0 < (L.flatMap f).length := by
    rw [len,llen]; exact Nat.mul_pos Fintype.card_pos (by omega)
  cases he : L.flatMap f with
  | nil => simp [he] at hp
  | cons i t =>
    rw [he] at nodup
    exact ⟨L,i,t,hL,all,he.symm,nodup,by rw [← he,len,llen],list_cyclic_successors i t nodup⟩

end
end DenseVTSpanning
