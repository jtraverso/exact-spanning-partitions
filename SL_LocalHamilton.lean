module

public import SL_RectangleHamilton
public import SL_HamiltonScale

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- The quantitative local directed Hamilton theorem. Only the rectangle
window, semidegrees, maximum ambient outdegree and the order occur as inputs. -/
private theorem hamilton_of_budgets {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Prop) (g b τ γ a : ℝ) (hb : 0 < b) (hbg : b ≤ g)
    (hgt : g ≤ τ) (htg : 16*τ ≤ γ) (hga : γ ≤ a) (ha : a ≤ 1)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hout : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (hmax : ∀ v, ((Finset.univ.filter (R v)).card:ℝ) ≤ a*Fintype.card V)
    {k q P : ℕ} (B : HamiltonScaleBounds (Fintype.card V) g b τ γ a k (4*k) q P) :
    ∃ (start : V) (cycle : List V), cycle.head? = some start ∧ cycle.Nodup ∧
      (cycle ++ [start]).IsChain R ∧ ∀ z, z ∈ cycle := by
  classical
  let m := Fintype.card V
  let cap := ⌊a*(m:ℝ)⌋₊
  have hm : 0 < m := Fintype.card_pos
  have hm' := (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  have hg : 0 < g := hb.trans_le hbg
  have ht : 0 < τ := hg.trans_le hgt
  have hγ : 0 < γ := by linarith only [ht,htg]
  have γ1 := hga.trans ha
  have g1 : g ≤ 1 := by linarith only [ht,hgt,htg,γ1]
  have hcap (v : V) : (Finset.univ.filter (R v)).card ≤ cap := Nat.le_floor (hmax v)
  let v := Classical.choice (inferInstance : Nonempty V)
  have hcp : 0 < cap :=
    (Nat.cast_pos.mp ((mul_pos hγ hm').trans_le (hout v))).trans_le (hcap v)
  have hreal : (cap:ℝ) ≤ a*m := Nat.floor_le (mul_nonneg (hγ.le.trans hga) hm'.le)
  exact rectangle_hamilton_cycle R g b τ γ _ _ _ _ cap B.Ppos hg g1 hb (hbg.trans g1)
    hgt (by linarith only [htg,γ1]) (by linarith only [hb,hbg,hgt]) hγ γ1
    B.residualScale B.degreeRoom hout hin hcap hcp (hreal.trans B.coverage)
    B.endpointRoom B.endpointBudget B.routeLength B.routeRoom B.routeLength B.routeRoom B.allCosts hrect


/-- The quantitative local directed Hamilton theorem. Only the rectangle
window, semidegrees, maximum ambient outdegree and the order occur as inputs. -/
theorem local_hamilton_of_rectangle {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Prop) (g b τ γ a : ℝ) (hb : 0 < b) (hbg : b ≤ g)
    (hgt : g ≤ τ) (htg : 16*τ ≤ γ) (hga : γ ≤ a) (ha : a ≤ 1)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hout : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (hmax : ∀ v, ((Finset.univ.filter (R v)).card:ℝ) ≤ a*Fintype.card V)
    (hlarge : 1000000*((hamiltonLadderCoverage a b:ℝ)+Real.log ((Fintype.card V:ℝ)+1)) ≤
      γ^2*g^3*Fintype.card V) :
    ∃ (start : V) (cycle : List V), cycle.head? = some start ∧ cycle.Nodup ∧
      (cycle ++ [start]).IsChain R ∧ ∀ z, z ∈ cycle := by
  exact hamilton_of_budgets R g b τ γ a hb hbg hgt htg hga ha hrect hout hin hmax
    (hamilton_scale_explicit _ g b τ γ a Fintype.card_pos hb hbg hgt htg hga ha hlarge)

/-- The local directed Hamilton theorem with a threshold depending only on the
parameters, independent of the physical order inside the logarithm. The rectangle
window, semidegrees, maximum ambient outdegree and the order occur as inputs. -/
theorem local_hamilton_at_threshold {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Prop) (g b τ γ a : ℝ) (hb : 0 < b) (hbg : b ≤ g)
    (hgt : g ≤ τ) (htg : 16*τ ≤ γ) (hga : γ ≤ a) (ha : a ≤ 1)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hout : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (hmax : ∀ v, ((Finset.univ.filter (R v)).card:ℝ) ≤ a*Fintype.card V)
    (hlarge : 1000000000*(a/b + Real.log (2/(γ*b*g))) ≤
      γ^2*g^3*Fintype.card V) :
    ∃ (start : V) (cycle : List V), cycle.head? = some start ∧ cycle.Nodup ∧
      (cycle ++ [start]).IsChain R ∧ ∀ z, z ∈ cycle := by
  exact hamilton_of_budgets R g b τ γ a hb hbg hgt htg hga ha hrect hout hin hmax
    (hamilton_scale_at_threshold _ g b τ γ a Fintype.card_pos hb hbg hgt htg hga ha hlarge)

end
end DenseVTSpanning
