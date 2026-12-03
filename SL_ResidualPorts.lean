module

public import SL_ResidualPhysicalFactor
public import SL_ResidualCycleAssignment
public import SL_LadderEndpoints

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Compatible endpoint counts are counts of actual distinct indices in the
chosen reservoir; repeated requests never duplicate an index in this count. -/
theorem indexed_ladder_hits {V : Type*} (R : V → V → Prop) (L : List (V × V)) (x y : V) :
    (Finset.univ.filter (fun i : Fin L.length => R (L.get i).1 x ∧ R y (L.get i).2)).card =
      ladderHits R L (x,y) := by
  classical
  have eqsum (K : List (V × V)) :
      (∑ i : Fin K.length, if R (K.get i).1 x ∧ R y (K.get i).2 then 1 else 0) =
        ladderHits R K (x,y) := by
    induction K with
    | nil => simp [ladderHits]
    | cons p t ih =>
      change (∑ i : Fin (t.length+1), if R ((p::t).get i).1 x ∧ R y ((p::t).get i).2 then (1:ℕ) else 0) = _
      rw [Fin.sum_univ_succ]
      change (if R p.1 x ∧ R y p.2 then 1 else 0) +
        (∑ i : Fin t.length, if R (t.get i).1 x ∧ R y (t.get i).2 then 1 else 0) = _
      rw [ih]
      rfl
  rw [Finset.card_filter]
  exact eqsum L

/-- Choose all compatible ports before deleting the absorbing vertices.
For *each* permitted deletion the surviving factor splits into disjoint
cycles; cutting one physical arc in each gives a path attached to its own
pair of ports. The capacity is measured in the original ambient graph. -/
theorem reserve_and_open_residual_cycles {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Prop) (g b τ γ : ℝ) (P q cap : ℕ)
    (hg : 0 < g) (hg1 : g ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (ht : 0 ≤ τ) (ht1 : τ ≤ 1/4)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hscale : 128 ≤ g*(b*(Fintype.card V:ℝ)))
    (hdegree : (2*τ+b/8+g/4)*(Fintype.card V:ℝ)+1 ≤ γ*Fintype.card V)
    (hout : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (hcap : ∀ v, (Finset.univ.filter (R v)).card ≤ cap) (hpos : 0 < cap)
    (hcharge : (cap:ℝ) ≤ (b*(Fintype.card V:ℝ)/128)*q)
    (hroom : 4*(P:ℝ) ≤ γ*Fintype.card V)
    (hbudget : 2*Real.log (Fintype.card V : ℝ) + (q:ℝ)*Real.log 2 < (P:ℝ)*γ^2/8)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ) :
    ∃ L : List (V × V), L.length = P ∧ (ladderEndpoints L).Nodup ∧
      ∀ W : Finset V, (W.card:ℝ) ≤ g*Fintype.card V/4 →
        let A := Finset.univ \ W
        ∃ p : Equiv.Perm (↥A), (∀ u : A, R u.val (p u).val) ∧
          (∀ C : ResidualFactorCycle p, b*(Fintype.card V:ℝ)/128 ≤ C.val.card) ∧
          ∃ port : ResidualFactorCycle p → Fin L.length, Function.Injective port ∧
            ∀ C : ResidualFactorCycle p, ∃ path : Fin C.val.card ≃ ↥C.val,
              (∀ i, i.val=0 → R (L.get (port C)).1 (path i).val.val) ∧
              (∀ i, i.val+1=C.val.card → R (path i).val.val (L.get (port C)).2) ∧
              ∀ i j, i.val+1=j.val → R (path i).val.val (path j).val.val := by
  classical
  obtain ⟨L,hL,hdis,hcover⟩ := ladder_endpoints_of_semidegree R P q γ hγ hγ1 hin hout hroom hbudget
  refine ⟨L,hL,hdis,?_⟩
  intro W hw
  let A := Finset.univ \ W
  let ι : A ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨p,hp,hsize⟩ := physical_residual_long_factor R W g b τ hg hg1 hb hb1 ht ht1 hscale hw
    hrect (fun v => hdegree.trans (hout v)) (fun v => hdegree.trans (hin v))
  let k := ⌈b*(Fintype.card V:ℝ)/128⌉₊
  have hk (C : ResidualFactorCycle p) : k ≤ C.val.card :=
    Nat.ceil_le.mpr (hsize C.val C.property.1 C.property.2)
  have pay : cap ≤ k*q := by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (b*(Fintype.card V:ℝ)/128)) (Nat.cast_nonneg q (α := ℝ))
    exact_mod_cast hcharge.trans h
  obtain ⟨port,cut,hinj,hpaths⟩ := assign_residual_factor_to_ladders R ι p
    (fun i : Fin L.length => (L.get i).1) (fun i => (L.get i).2) k q cap hp hk
    (fun y => by rw [indexed_ladder_hits]; exact hcover _) (fun i => hcap _) hpos pay
  refine ⟨p,hp,fun C => hsize C.val C.property.1 C.property.2,port,hinj,?_⟩
  intro C
  obtain ⟨_,_,he,hf,path,hfirst,hlast,hchain⟩ := hpaths C
  exact ⟨path,fun i hi => by rw [hfirst i hi]; exact he,
    fun i hi => by rw [hlast i hi]; exact hf, hchain⟩

end
end DenseVTSpanning
