module

public import SL_ResidualCycleAssignment
public import SL_LadderSwitch
public import SL_ResidualPhysicalFactor

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Absorb every cycle of the physical residual factor into one carrier
cycle. Its complement is represented by an embedding. The capacity bound
uses out-degrees in the entire ambient digraph. The output is one simple
directed cycle visiting every ambient vertex. -/
theorem absorb_residual_factor_hamilton {V U L : Type*} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] [Fintype L] [DecidableEq L] {h : ℕ}
    (R : V → V → Prop) [DecidableRel R] (ι : U ↪ V) (p : Equiv.Perm U)
    (a b : L × Fin (h+1) → V) (B : L → Fin h → List V)
    (conn : L × Fin (h+1) → List V)
    (ladders : List L) (first : L × Fin (h+1)) (rest : List (L × Fin (h+1)))
    (hnodL : ladders.Nodup) (hallL : ∀ l, l ∈ ladders)
    (horder : (first :: rest).Perm (ladders.flatMap (fun l => (List.finRange (h+1)).map (Prod.mk l))))
    (holdpath : ∀ l i, (rungVertices (fun j => a (l,j)) (fun j => b (l,j))
      (ordinaryLadderBodies (B l)) i).IsChain R)
    (hshift : ∀ l (i : Fin h), (a (l,i.succ) :: (B l i ++ [b (l,i.succ)])).IsChain R)
    (hconn : (first :: (rest ++ [first])).IsChain (fun i j => (b i :: (conn i ++ [a j])).IsChain R))
    (hold : (rungCircuit a b (fun i => ordinaryLadderBodies (B i.1) i.2) conn (first::rest)).Nodup)
    (hres : ∀ z, z ∈ rungCircuit a b (fun i => ordinaryLadderBodies (B i.1) i.2) conn (first::rest)
      ↔ ¬ ∃ u, ι u = z)
    (k q cap : ℕ) (hfactor : ∀ u, R (ι u) (ι (p u)))
    (hmin : ∀ C : ResidualFactorCycle p, k ≤ C.val.card)
    (hcover : ∀ y : U, q ≤ (Finset.univ.filter
      (fun l => R (a (l,0)) (ι (p y)) ∧ R (ι y) (b (l,0)))).card)
    (hcap : ∀ l, (Finset.univ.filter (R (a (l,0)))).card ≤ cap)
    (hpos : 0 < cap) (henough : cap ≤ k*q) :
    ∃ cycle : List V, cycle.head? = some (a first) ∧ cycle.Nodup ∧
      (cycle ++ [a first]).IsChain R ∧ ∀ z, z ∈ cycle := by
  classical
  obtain ⟨port,body,hpi,hbody,hdis,hpartition⟩ := residual_ladder_bodies R ι p
    (fun l => a (l,0)) (fun l => b (l,0)) k q cap hfactor hmin hcover hcap hpos henough
  let hit (l : L) := ∃ C, port C = l
  let active (l : L) := decide (hit l)
  let E (l : L) := if hl : hit l then body (Classical.choose hl) else []
  have hon (l : L) (hl : hit l) : active l = true := by simp [active,hl]
  have hoff (l : L) (hl : ¬hit l) : active l = false := by simp [active,hl]
  have huse (l : L) : (if active l then E l else []) = E l := by
    by_cases hl : hit l
    · simp only [hon l hl,if_true]
    · simp [hoff l hl,E,hl]
  have matched (C : ResidualFactorCycle p) : E (port C) = body C := by
    have hh : hit (port C) := ⟨C,rfl⟩
    have hsel : Classical.choose hh = C := hpi (Classical.choose_spec hh)
    simpa only [E,dif_pos hh,hsel]
  have hmem (l : L) (v : V) : v ∈ E l ↔ ∃ C, port C = l ∧ v ∈ body C := by
    constructor
    · intro hv
      by_cases hl : hit l
      · exact ⟨Classical.choose hl,Classical.choose_spec hl,by simpa only [E,dif_pos hl] using hv⟩
      · exfalso
        simpa [E,hl] using hv
    · rintro ⟨C,rfl,hC⟩
      simpa only [matched] using hC
  let all := ladders.flatMap E
  have hadded : ladders.flatMap (fun l => if active l then E l else []) = all := by
    simp only [huse,all]
  have hcoverage (z : V) : z ∈ all ↔ ∃ u, ι u = z := by
    constructor
    · intro hz
      obtain ⟨l,_,hE⟩ := List.mem_flatMap.mp hz
      obtain ⟨C,_,hC⟩ := (hmem l z).mp hE
      obtain ⟨u,_,hu⟩ := ((hbody C).2.2 z).mp hC
      exact ⟨u,hu⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨C,hC,_⟩ := hpartition u
      exact List.mem_flatMap.mpr ⟨port C,hallL _,(hmem _ _).mpr ⟨C,rfl,hC⟩⟩
  have enod : all.Nodup := by
    apply List.nodup_flatMap.mpr
    constructor
    · intro l _
      by_cases hl : hit l
      · simpa only [E,dif_pos hl] using (hbody (Classical.choose hl)).1
      · simp [E,hl]
    · apply hnodL.imp
      intro l t hne
      apply List.disjoint_left.mpr
      intro z hz hw
      obtain ⟨C,hC,hz⟩ := (hmem l z).mp hz
      obtain ⟨D,hD,hw⟩ := (hmem t z).mp hw
      have hCd : C ≠ D := fun he => hne (hC.symm.trans ((congrArg port he).trans hD))
      exact List.disjoint_left.mp (hdis C D hCd) hz hw
  let old (i : L × Fin (h+1)) := ordinaryLadderBodies (B i.1) i.2
  let alt (i : L × Fin (h+1)) :=
    if active i.1 then switchedLadderBodies (B i.1) (E i.1) i.2 else old i
  let before := rungCircuit a b old conn (first :: rest)
  have nover : List.Disjoint before all := by
    apply List.disjoint_left.mpr
    intro z h₁ h₂
    exact (hres z).mp h₁ ((hcoverage z).mp h₂)
  have hchain (i : L × Fin (h+1)) : (rungVertices a b alt i).IsChain R := by
    obtain ⟨l,i⟩ := i
    by_cases hl : hit l
    · refine Fin.cases ?_ (fun j => ?_) i
      · let C := Classical.choose hl
        have hc : port C = l := Classical.choose_spec hl
        have hE : E l = body C := by rw [← hc,matched]
        simpa [rungVertices,alt,hon l hl,switchedLadderBodies,hE,hc] using (hbody C).2.1
      · simpa [rungVertices,alt,hon l hl,switchedLadderBodies] using hshift l j
    · simpa [rungVertices,alt,hoff l hl,old] using holdpath l i
  obtain ⟨_,hs⟩ := simultaneous_ladder_switch R a b B active E conn ladders first rest horder
  dsimp only at hs
  obtain ⟨hclose,hnod,hunion⟩ := hs hchain hconn hold
    (hadded.symm ▸ enod) (hadded.symm ▸ nover)
  refine ⟨rungCircuit a b alt conn (first :: rest),rfl,hnod,hclose,?_⟩
  intro z
  apply (hunion z).mpr
  by_cases hu : ∃ u, ι u = z
  · exact Or.inr (hadded.symm ▸ (hcoverage z).mpr hu)
  · exact Or.inl ((hres z).mpr hu)

/-- A small carrier cycle of disjoint ladder rungs with enough compatible
ports absorbs its entire complement. The residual permutation and all the
paths inserted into the carrier are chosen inside the proof. -/
theorem absorb_small_rung_circuit {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {h : ℕ}
    (R : V → V → Prop) (a b : L × Fin (h+1) → V)
    (B : L → Fin h → List V) (conn : L × Fin (h+1) → List V)
    (ladders : List L) (first : L × Fin (h+1)) (rest : List (L × Fin (h+1)))
    (hnodL : ladders.Nodup) (hallL : ∀ l, l ∈ ladders)
    (horder : (first :: rest).Perm (ladders.flatMap (fun l => (List.finRange (h+1)).map (Prod.mk l))))
    (holdpath : ∀ l i, (rungVertices (fun j => a (l,j)) (fun j => b (l,j))
      (ordinaryLadderBodies (B l)) i).IsChain R)
    (hshift : ∀ l (i : Fin h), (a (l,i.succ) :: (B l i ++ [b (l,i.succ)])).IsChain R)
    (hconn : (first :: (rest ++ [first])).IsChain (fun i j => (b i :: (conn i ++ [a j])).IsChain R))
    (hold : (rungCircuit a b (fun i => ordinaryLadderBodies (B i.1) i.2) conn (first::rest)).Nodup)
    (g β τ : ℝ) (q cap : ℕ)
    (hg : 0 < g) (hg1 : g ≤ 1) (hb : 0 < β) (hb1 : β ≤ 1) (ht : 0 ≤ τ) (ht1 : τ ≤ 1/4)
    (hscale : 128 ≤ g*(β*(Fintype.card V:ℝ)))
    (hsmall : ((rungCircuit a b (fun i => ordinaryLadderBodies (B i.1) i.2) conn
      (first::rest)).toFinset.card : ℝ) ≤ g*Fintype.card V/4)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g β τ)
    (hout : ∀ v, (2*τ+β/8+g/4)*(Fintype.card V:ℝ)+1 ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ v, (2*τ+β/8+g/4)*(Fintype.card V:ℝ)+1 ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (hcover : ∀ x y : V, q ≤ (Finset.univ.filter
      (fun l => R (a (l,0)) x ∧ R y (b (l,0)))).card)
    (hcap : ∀ l, (Finset.univ.filter (R (a (l,0)))).card ≤ cap)
    (hpos : 0 < cap) (hpay : (cap:ℝ) ≤ (β*(Fintype.card V:ℝ)/128)*q) :
    ∃ cycle : List V, cycle.head? = some (a first) ∧ cycle.Nodup ∧
      (cycle ++ [a first]).IsChain R ∧ ∀ z, z ∈ cycle := by
  classical
  let old := rungCircuit a b (fun i => ordinaryLadderBodies (B i.1) i.2) conn (first::rest)
  let W := old.toFinset
  let A := Finset.univ \ W
  let ι : ↥A ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨p,hphysical,hlong⟩ := physical_residual_long_factor R W g β τ
    hg hg1 hb hb1 ht ht1 hscale hsmall hrect hout hin
  let k := ⌈β*(Fintype.card V:ℝ)/128⌉₊
  have hk (C : ResidualFactorCycle p) : k ≤ C.val.card :=
    Nat.ceil_le.mpr (hlong C.val C.property.1 C.property.2)
  have hcharge : cap ≤ k*q := by
    have hc := mul_le_mul_of_nonneg_right (Nat.le_ceil (β*(Fintype.card V:ℝ)/128))
      (Nat.cast_nonneg q (α := ℝ))
    change cap ≤ ⌈β*(Fintype.card V:ℝ)/128⌉₊*q
    exact_mod_cast hpay.trans hc
  apply absorb_residual_factor_hamilton R ι p a b B conn ladders first rest hnodL hallL horder
    holdpath hshift hconn hold _ k q cap hphysical hk (fun y => hcover _ _) hcap hpos hcharge
  intro z
  change z ∈ old ↔ ¬ ∃ u : A, u.val = z
  constructor
  · rintro hz ⟨u,rfl⟩
    exact (Finset.mem_sdiff.mp u.property).2 (List.mem_toFinset.mpr hz)
  · intro hn
    by_contra hz
    apply hn
    exact ⟨⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa only [W,List.mem_toFinset] using hz⟩⟩,rfl⟩

end
end DenseVTSpanning
