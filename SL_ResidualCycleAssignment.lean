module

public import SL_Hall
public import Mathlib

@[expose] public section
namespace DenseVTSpanning

open Equiv.Perm
open scoped Classical BigOperators
noncomputable section

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Actual nonempty vertex sets of the permutation cycles, including singleton cycles. -/
abbrev ResidualFactorCycle (p : Equiv.Perm U) :=
  {C : Finset U // C.Nonempty ∧ p.IsCycleOn (C : Set U)}

private theorem residualCycle_eq_of_mem {p : Equiv.Perm U} {C D : ResidualFactorCycle p}
    {x : U} (hc : x ∈ C.val) (hd : x ∈ D.val) : C = D := by
  have sub (A B : ResidualFactorCycle p) (ha : x ∈ A.val) (hb : x ∈ B.val) : A.val ⊆ B.val := by
    intro y hy
    obtain ⟨n,_,he⟩ := A.property.2.exists_pow_eq ha hy
    rw [← he]
    exact (B.property.2.1.mapsTo.perm_pow n) hb
  exact Subtype.ext (Finset.Subset.antisymm (sub C D hc hd) (sub D C hd hc))

/-- Each residual point lies in exactly one of the cycles used for the Hall assignment. -/
theorem residualFactorCycle_partition (p : Equiv.Perm U) (x : U) :
    ∃! C : ResidualFactorCycle p, x ∈ C.val := by
  classical
  let C := Finset.univ.filter (p.SameCycle x)
  have hm (v : U) : v ∈ C ↔ p.SameCycle x v := by simp [C]
  have hx : x ∈ C := (hm x).mpr SameCycle.rfl
  have hc : p.IsCycleOn (C : Set U) := by
    constructor
    · apply p.bijOn
      intro y
      change p y ∈ C ↔ y ∈ C
      rw [hm,hm,sameCycle_apply_right]
    · intro a ha b hb
      exact ((hm a).mp ha).symm.trans ((hm b).mp hb)
  refine ⟨⟨C,⟨x,hx⟩,hc⟩,hx,?_⟩
  intro D hd
  exact residualCycle_eq_of_mem hd hx

/-- Counting disjoint actual cycles of minimum order k gives the residual bound. -/
theorem residualFactorCycle_count_le (p : Equiv.Perm U) (k : ℕ)
    (hmin : ∀ C : ResidualFactorCycle p, k ≤ C.val.card) :
    Fintype.card (ResidualFactorCycle p) * k ≤ Fintype.card U := by
  classical
  let inc (C : ResidualFactorCycle p) (z : U) : Prop := z ∈ C.val
  have hh : (Finset.univ : Finset (ResidualFactorCycle p)).card * k ≤
      (Finset.univ : Finset U).card * 1 := by
    apply Finset.card_mul_le_card_mul inc
    · intro c hc
      apply (hmin c).trans
      apply Finset.card_le_card
      intro z hz
      exact (Finset.mem_bipartiteAbove inc).2 ⟨Finset.mem_univ _,hz⟩
    · intro z hz
      apply Finset.card_le_one.mpr
      intro C hC D hD
      exact residualCycle_eq_of_mem ((Finset.mem_bipartiteBelow inc).1 hC).2
        ((Finset.mem_bipartiteBelow inc).1 hD).2
  simpa using hh

/-- Opening the physical arc z to p(z) gives the explicit simple path whose
first point is p(z), last point is z, and whose positions are exactly the cycle. -/
theorem residualFactorCycle_open {p : Equiv.Perm U} (C : ResidualFactorCycle p)
    (z : U) (hz : z ∈ C.val) :
    ∃ path : Fin C.val.card ≃ ↥C.val,
      (∀ i, i.val = 0 → (path i).val = p z) ∧
      (∀ i, i.val+1 = C.val.card → (path i).val = z) ∧
      ∀ i j, i.val+1 = j.val → p (path i).val = (path j).val := by
  classical
  have hhead : p z ∈ C.val := C.property.2.1.mapsTo hz
  let f (i : Fin C.val.card) : ↥C.val :=
    ⟨(p ^ i.val) (p z), (C.property.2.1.mapsTo.perm_pow i.val) hhead⟩
  have hinj : Function.Injective f := by
    intro i j h
    have hp : (p ^ i.val) (p z) = (p ^ j.val) (p z) := congrArg Subtype.val h
    have he := (C.property.2.pow_apply_eq_pow_apply hhead).mp hp
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using he)
  have hsur : Function.Surjective f := by
    intro u
    obtain ⟨i,hi,he⟩ := C.property.2.exists_pow_eq hhead u.property
    exact ⟨⟨i,hi⟩,Subtype.ext he⟩
  refine ⟨Equiv.ofBijective f ⟨hinj,hsur⟩,?_,?_,?_⟩
  · intro i hi
    change (p ^ i.val) (p z) = p z
    simp [hi]
  · intro i hi
    change (p ^ i.val) (p z) = z
    rw [← mul_apply, ← pow_succ, hi]
    exact C.property.2.pow_card_apply hz
  · intro i j hij
    change p ((p ^ i.val) (p z)) = (p ^ j.val) (p z)
    rw [← mul_apply, ← pow_succ', hij]

/-- Assign all cycles of a residual successor permutation to distinct ladders
in the ambient digraph and open each at a designated physical arc. The port
degree cap is taken on the ambient type V, while all cycle lengths are on U. -/
theorem assign_residual_factor_to_ladders {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] (R : V → V → Prop) [DecidableRel R]
    (ι : U ↪ V) (p : Equiv.Perm U) (entry exit : L → V) (k q cap : ℕ)
    (hfactor : ∀ u, R (ι u) (ι (p u)))
    (hmin : ∀ C : ResidualFactorCycle p, k ≤ C.val.card)
    (hcover : ∀ y : U, q ≤ (Finset.univ.filter
      (fun l => R (entry l) (ι (p y)) ∧ R (ι y) (exit l))).card)
    (hcap : ∀ l, (Finset.univ.filter (R (entry l))).card ≤ cap)
    (hpos : 0 < cap) (henough : cap ≤ k*q) :
    ∃ (ladder : ResidualFactorCycle p → L) (cut : ResidualFactorCycle p → U),
      Function.Injective ladder ∧ ∀ C, cut C ∈ C.val ∧
        R (ι (cut C)) (ι (p (cut C))) ∧ R (entry (ladder C)) (ι (p (cut C))) ∧
        R (ι (cut C)) (exit (ladder C)) ∧
        ∃ path : Fin C.val.card ≃ ↥C.val,
          (∀ i, i.val = 0 → (path i).val = p (cut C)) ∧
          (∀ i, i.val+1 = C.val.card → (path i).val = cut C) ∧
          ∀ i j, i.val+1 = j.val → R (ι (path i).val) (ι (path j).val) := by
  classical
  obtain ⟨ladder,cut,hinj,hgood⟩ := matchCycleArcsToLadders R
    (fun C : ResidualFactorCycle p => C.val) (fun y => ι (p y)) ι entry exit k q cap
    (fun hc hd => residualCycle_eq_of_mem hc hd) (ι.injective.comp p.injective)
    (fun _ y _ => hfactor y) hmin hcover hcap hpos henough
  refine ⟨ladder,cut,hinj,?_⟩
  intro C
  obtain ⟨hc,harc,hen,hex⟩ := hgood C
  obtain ⟨path,hstart,hend,hstep⟩ := residualFactorCycle_open C (cut C) hc
  refine ⟨hc,harc,hen,hex,path,hstart,hend,?_⟩
  intro i j hij
  simpa only [hstep i j hij] using hfactor (path i).val

/-- The matched opened cycles supply disjoint ladder bodies as actual lists.
Their vertex sets exhaust the embedded residual carrier, one list per orbit. -/
theorem residual_ladder_bodies {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] (R : V → V → Prop) [DecidableRel R]
    (ι : U ↪ V) (p : Equiv.Perm U) (entry exit : L → V) (k q cap : ℕ)
    (hfactor : ∀ u, R (ι u) (ι (p u)))
    (hmin : ∀ C : ResidualFactorCycle p, k ≤ C.val.card)
    (hcover : ∀ y : U, q ≤ (Finset.univ.filter
      (fun l => R (entry l) (ι (p y)) ∧ R (ι y) (exit l))).card)
    (hcap : ∀ l, (Finset.univ.filter (R (entry l))).card ≤ cap)
    (hpos : 0 < cap) (henough : cap ≤ k*q) :
    ∃ (ladder : ResidualFactorCycle p → L) (body : ResidualFactorCycle p → List V),
      Function.Injective ladder ∧
      (∀ C, (body C).Nodup ∧ (entry (ladder C) :: (body C ++ [exit (ladder C)])).IsChain R ∧
        ∀ v, v ∈ body C ↔ ∃ u ∈ C.val, ι u = v) ∧
      (∀ C D, C ≠ D → List.Disjoint (body C) (body D)) ∧
      ∀ u, ∃! C, ι u ∈ body C := by
  classical
  obtain ⟨ladder,cut,hinj,hs⟩ := assign_residual_factor_to_ladders R ι p entry exit k q cap
    hfactor hmin hcover hcap hpos henough
  choose path hstart hend hstep using (fun C => (hs C).2.2.2.2)
  let f (C : ResidualFactorCycle p) (i : Fin C.val.card) := ι (path C i).val
  let body (C : ResidualFactorCycle p) := List.ofFn (f C)
  have hmem (C : ResidualFactorCycle p) (v : V) :
      v ∈ body C ↔ ∃ u ∈ C.val, ι u = v := by
    rw [show body C = List.ofFn (f C) from rfl, List.mem_ofFn']
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨(path C i).val,(path C i).property,hi⟩
    · rintro ⟨u,hu,he⟩
      refine ⟨(path C).symm ⟨u,hu⟩,?_⟩
      simpa only [f,(path C).apply_symm_apply] using he
  refine ⟨ladder,body,hinj,?_,?_,?_⟩
  · intro C
    have hp : 0 < C.val.card := Finset.card_pos.mpr C.property.1
    have hn : body C ≠ [] := by
      intro he
      exact (Nat.ne_of_gt hp) (List.ofFn_eq_nil_iff.mp he)
    have hhead : (body C).head? = some (ι (p (cut C))) := by
      rw [List.head?_eq_some_head hn]
      change some ((List.ofFn (f C)).head _) = _
      rw [List.head_ofFn]
      exact congrArg some (congrArg ι (hstart C _ rfl))
    have hlast : (body C).getLast? = some (ι (cut C)) := by
      rw [List.getLast?_eq_some_getLast hn]
      change some ((List.ofFn (f C)).getLast _) = _
      rw [List.getLast_ofFn]
      exact congrArg some (congrArg ι (hend C _ (by dsimp; omega)))
    have hbody : (body C).IsChain R := List.isChain_ofFn.mpr (fun i hi =>
      hstep C ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl)
    have hentry : (entry (ladder C) :: body C).IsChain R := by
      apply List.isChain_cons.mpr
      refine ⟨?_,hbody⟩
      intro y hy
      rw [hhead] at hy
      obtain rfl : ι (p (cut C)) = y := Option.mem_some_iff.mp hy
      exact (hs C).2.2.1
    refine ⟨?_,?_,hmem C⟩
    · apply List.pairwise_ofFn.mpr
      intro i j hij he
      exact (ne_of_lt hij) ((path C).injective (Subtype.ext (ι.injective he)))
    · change ((entry (ladder C) :: body C) ++ [exit (ladder C)]).IsChain R
      apply hentry.append (List.isChain_singleton _)
      intro y hy z hz
      rw [List.getLast?_cons_of_ne_nil hn,hlast] at hy
      have hy' : y = ι (cut C) := (Option.mem_some_iff.mp hy).symm
      have hz' : z = exit (ladder C) := (Option.mem_some_iff.mp hz).symm
      simpa only [hy',hz'] using (hs C).2.2.2.1
  · intro C D hne
    apply List.disjoint_left.mpr
    intro v hv hw
    obtain ⟨u,hu,he⟩ := (hmem C v).mp hv
    obtain ⟨z,hz,hz'⟩ := (hmem D v).mp hw
    have huz : u = z := ι.injective (he.trans hz'.symm)
    exact hne (residualCycle_eq_of_mem hu (huz.symm ▸ hz))
  · intro u
    obtain ⟨C,hC,hu⟩ := residualFactorCycle_partition p u
    refine ⟨C,(hmem C (ι u)).mpr ⟨u,hC,rfl⟩,?_⟩
    intro D hD
    obtain ⟨z,hz,he⟩ := (hmem D (ι u)).mp hD
    exact hu D ((ι.injective he) ▸ hz)

end
end DenseVTSpanning
