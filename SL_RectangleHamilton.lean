module

public import SL_LadderRungData
public import SL_RungBudget
public import SL_LadderOrder
public import SL_AbsorbResidualPaths
public import SL_ResidualPorts
public import SL_ProjectedShortRoute

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Directed Hamiltonicity of a balanced rectangle relation. All premises are
degree, cut and scalar size inequalities, prior to selecting any paths,
factor, absorbing cycle, or ladder. -/
theorem rectangle_hamilton_cycle {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Prop) (g b τ γ : ℝ) (P k h q cap : ℕ) (hP : 0 < P)
    (hg : 0 < g) (hg1 : g ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hgt : g ≤ τ) (ht1 : τ ≤ 1/4) (hbt : b/2 ≤ τ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hscale : 128 ≤ g*(b*(Fintype.card V:ℝ)))
    (hdeg : (2*τ+b/8+g/4)*(Fintype.card V:ℝ)+1 ≤ γ*Fintype.card V)
    (hout : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (hcap : ∀ v, (Finset.univ.filter (R v)).card ≤ cap) (hpos : 0 < cap)
    (hcharge : (cap:ℝ) ≤ (b*(Fintype.card V:ℝ)/128)*q)
    (hroom : 4*(P:ℝ) ≤ γ*Fintype.card V)
    (hbudget : 2*Real.log (Fintype.card V : ℝ) + (q:ℝ)*Real.log 2 < (P:ℝ)*γ^2/8)
    (hsplen : 2 < ((4*k:ℕ):ℝ)*g) (hspmax : ((4*k:ℕ):ℝ)+2 < b*Fintype.card V/2)
    (hlen : 2 < (h:ℝ)*g) (hmax : (h:ℝ)+2 < b*Fintype.card V/2)
    (hcost : ((2*P + P*(4*k+2) + P*k*(h+2) + P*(k+1)*(h+2) : ℕ):ℝ) ≤
      g*Fintype.card V/4)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ) :
    ∃ (start : V) (cycle : List V), cycle.head? = some start ∧ cycle.Nodup ∧
      (cycle ++ [start]).IsChain R ∧ ∀ z, z ∈ cycle := by
  classical
  let m : ℝ := Fintype.card V
  have hm : 0 < (Finset.univ : Finset V).card := by simpa using (Fintype.card_pos : 0 < Fintype.card V)
  have hm₀ : 0 ≤ m := Nat.cast_nonneg _
  have ht : 0 ≤ τ := hg.le.trans hgt
  have h2 : 2*τ*m ≤ γ*m := by
    change (2*τ+b/8+g/4)*m+1 ≤ γ*m at hdeg
    nlinarith only [hdeg,mul_nonneg hb.le hm₀,mul_nonneg hg.le hm₀]
  have ho (x : V) : 2*τ*(Finset.univ : Finset V).card ≤ ((Finset.univ.filter (R x)).card:ℝ) := by
    simpa only [Finset.card_univ] using h2.trans (hout x)
  have hi (y : V) : 2*τ*(Finset.univ : Finset V).card ≤ ((Finset.univ.filter (fun x => R x y)).card:ℝ) := by
    simpa only [Finset.card_univ] using h2.trans (hin y)
  obtain ⟨L,hL,hnd,hcover⟩ := ladder_endpoints_of_semidegree R P q γ hγ hγ1 hin hout hroom hbudget
  let I := Fin L.length
  letI : Nonempty I := ⟨⟨0,by omega⟩⟩
  have hcI : Fintype.card I = P := by simpa only [I,Fintype.card_fin] using hL
  let ends : I × Bool ↪ V := ⟨ladderEndMap L,ladderEndMap_injective L hnd⟩
  let T := Finset.univ.image ends
  have hT : T.card ≤ 2*P := by
    calc
      _ ≤ (Finset.univ : Finset (I × Bool)).card := Finset.card_image_le
      _ = _ := by simp [Fintype.card_prod,hcI,Nat.mul_comm]
  let S := P*(4*k+2) + P*k*(h+2)
  let J := I × Fin (k+1)
  have hcJ : Fintype.card J = P*(k+1) := by simp [J,Fintype.card_prod,hcI]
  have relax (t : ℕ) (hh : t ≤ 2*P+P*(4*k+2)+P*k*(h+2)+P*(k+1)*(h+2)) :
      (t:ℝ) ≤ g*(Finset.univ : Finset V).card/2 := by
    have hx := (Nat.cast_le (α := ℝ)).mpr hh
    rw [Finset.card_univ]
    linarith only [hx,hcost,mul_nonneg hg.le (Nat.cast_nonneg (Fintype.card V): (0:ℝ) ≤ _)]
  obtain ⟨p⟩ := physical_ladders_of_rectangles R Finset.univ ∅ T ends k h g b τ hm hb hg hgt hbt
    hrect (rectangle_transpose R Finset.univ g b τ hrect) (fun u _ => ho u) (fun v _ => hi v)
    hsplen (by simpa only [Finset.card_univ] using hspmax) hlen (by simpa only [Finset.card_univ] using hmax)
    (relax _ (by rw [Finset.card_empty,hcI]; omega)) (fun z => ⟨by simp,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩⟩)
  let U := routeVertices p.spine ∪ routeVertices p.path
  have hU : U.card ≤ S := by simpa only [S,hcI] using physical_ladders_vertex_budget p
  obtain ⟨paths,simple,disjoint,inside⟩ := physical_ladder_rung_data p
  obtain ⟨lad,first,rest,hlad,all,order,nodup,card,cyc⟩ := ladder_cyclic_order (I:=I) k
  let next := (first::rest).formPerm
  have sz : (first::rest).length = P*(k+1) := card.trans (by rw [hcI])
  obtain ⟨conn,clen,cpath,_,hC,_,_,_,_⟩ := rectangle_connects_rungs_to_cycle R Finset.univ ∅ U
    (ladderA p) (ladderB p) (ladderOrd p) next first rest nodup cyc paths simple disjoint
    (fun i v hv => ⟨by simp,inside i v hv⟩) (fun i => rung_boundary_distinct _ _ _ simple disjoint i (next i))
    g b τ h hm hb hg hgt hbt (relax _ (by
      rw [Finset.card_empty,zero_add]
      change U.card + Fintype.card J*(h+2) ≤ _
      rw [hcJ]; dsimp [S] at hU; omega))
    hrect (fun i => ho _) (fun x _ => hi x) hlen (by simpa only [Finset.card_univ] using hmax)
  have small : ((rungCircuit (ladderA p) (ladderB p) (ladderOrd p) conn (first::rest)).toFinset.card:ℝ) ≤ g*m/4 := by
    apply le_trans _ hcost
    apply Nat.cast_le.mpr
    have hh := rung_circuit_vertex_bound _ _ _ conn (first::rest) U h inside clen
    rw [sz] at hh
    dsimp [S] at hU
    have := Nat.mul_le_mul_left (P*(k+1)) (show h ≤ h+2 by omega)
    omega
  have join : (first :: (rest ++ [first])).IsChain
      (fun i j => (ladderB p i :: (conn i ++ [ladderA p j])).IsChain R) :=
    cyc.imp (fun {i j} he => by simpa only [← he] using cpath i)
  obtain ⟨C,hex⟩ := absorb_small_rung_circuit R (ladderA p) (ladderB p) (ladderBody p) conn lad first rest
    hlad all (order ▸ List.Perm.refl _) (fun i j => paths (i,j)) (physical_ladder_shifted_chain p) join hC
    g b τ q cap hg hg1 hb hb1 ht ht1 hscale small hrect (fun v => hdeg.trans (hout v))
    (fun v => hdeg.trans (hin v)) (fun x y => by
      simp only [ladderA_zero,ladderB_zero]
      change q ≤ (Finset.univ.filter (fun i : Fin L.length => R (L.get i).1 x ∧ R y (L.get i).2)).card
      rw [indexed_ladder_hits]; exact hcover _) (fun l => hcap _) hpos hcharge
  exact ⟨ladderA p first,C,hex⟩

end
end DenseVTSpanning
