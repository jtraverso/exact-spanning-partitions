module

public import SL_ComponentTerminals
public import SL_OrdinaryRequestConnectors
public import SL_OrdinaryPlanLoads
public import SL_OrdinaryFreeOrders
public import SL_PhysicalBlockScale

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- The ordinary physical connectors and the original path terminals are
charged to the same free-order table. Before any auxiliary single-block
closure, no externally supplied counts or quota bounds are required. -/
theorem ordinary_request_free_quotas {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = false)
    (hR : Compatible G F L R) (hb : Budget ε P G F J extra) (ha : 0 < α)
    (ha1 : α ≤ 1) (hε : ε ≤ α^3/2048) (hL : 4096/α^3 ≤ (L:ℝ)) :
    ∃ (z : Fin t → PhysicalConnectorType G P → ℕ)
      (out : PhysicalConnectorCopies G P z × Bool ↪ V n) (s : Fin t → Fin P.r → ℕ),
      let T := componentBlockTerminals z out R
      (∀ i, (∑ b, s i b) + (∑ b, (T i b).card) = R.order i) ∧
      (∀ b, (∑ i, s i b) + (∑ i, (T i b).card) + (F.filter (fun v => P.block v=b)).card =
        (Finset.univ.filter (fun v => P.block v=b)).card) ∧
      (∀ i b, (R.order i:ℝ)/(16*(P.r:ℝ)) ≤ (s i b:ℝ)) ∧
      (∀ i e, 2 ≤ z i e ∧ z i e ≤ 3) ∧
      (∀ i b, (T i b).card % 2 = 0 ∧ (T i b).card ≤ 6*P.r+2) ∧
      (∀ i b v, v ∈ T i b → P.block v = b ∧ v ∉ F) ∧
      (∀ i j, i ≠ j → ∀ b c, Disjoint (T i b) (T j c)) ∧
      (∀ w, P.block (out w) = physicalConnectorEnds G P w.1.1 w.2 ∧
        out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧
        ¬ Internal P (out (j,false)) (out (j,true)) := by
  obtain ⟨z,out,hz,_,_,par,hout,hedge⟩ := ordinary_request_physical_connectors
    hG hP hp hR hb ha hε hL
  let T := componentBlockTerminals z out R
  obtain ⟨hcnt,hloc,hdis⟩ := component_block_terminals_spec z out hR hout
  have bound (i b) : (T i b).card ≤ 6*P.r+2 :=
    (hcnt i b).trans_le (ordinary_layer_terminal_load hp R i b (z i) (fun e => (hz i e).2))
  let m := (Finset.univ.filter (fun v => P.block v = (⟨0,hP.1⟩ : Fin P.r))).card
  let fault (b : Fin P.r) := (F.filter (fun v => P.block v=b)).card
  have size : P.r*m = n := physical_block_order P hG hP _
  have mpos : 0 < m := by
    obtain ⟨u,hu⟩ := hP.2.2.1 ⟨0,hP.1⟩
    exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  have same (b : Fin P.r) : (Finset.univ.filter (fun v => P.block v=b)).card = m :=
    Nat.eq_of_mul_eq_mul_left hP.1 ((physical_block_order P hG hP b).trans size.symm)
  have maps : (F : Set (V n)).MapsTo P.block (Finset.univ : Finset (Fin P.r)) :=
    fun _ _ => Finset.mem_univ _
  have fs : F.card = ∑ b, fault b := Finset.card_eq_sum_card_fiberwise maps
  have hf' : (F.card:ℝ) ≤ ε*n := by
    obtain ⟨j,_,h⟩ := hb.2
    apply le_trans _ h
    exact_mod_cast (show F.card ≤ F.card+extra+j+_ by omega)
  have rm : (P.r:ℝ)*m = n := by exact_mod_cast size
  have hpow : α^2 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le ha1 2
  have hra := hP.2.1
  have hgeo : (P.r:ℝ)*α^3 ≤ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hra (sq_nonneg α),hpow]
  have hf (b) : 2*fault b ≤ m := by
    have hsub : (fault b:ℝ) ≤ F.card := by exact_mod_cast Finset.card_filter_le F (fun v => P.block v=b)
    have hh := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n (α:=ℝ))
    rw [← rm] at hh hf'
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have gcap := mul_le_mul_of_nonneg_right hgeo hm0
    have hreal : 2*(fault b:ℝ) ≤ m := by
      nlinarith only [hsub,hf',hh,gcap,hm0]
    exact_mod_cast hreal
  have rpos : (1:ℝ) ≤ P.r := by exact_mod_cast hP.1
  have r2 : (P.r:ℝ) ≤ (P.r:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr rpos) (Nat.cast_nonneg P.r (α:=ℝ))]
  have scaled : (P.r:ℝ)^2*α^3 ≤ 4 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg P.r) ha.le) hra 2
    nlinarith only [mul_le_mul_of_nonneg_right hsq ha.le,ha1]
  have order : 144*(P.r:ℝ)^2 ≤ L := by
    apply (le_of_mul_le_mul_right ?_ (pow_pos ha 3) : 144*(P.r:ℝ)^2 ≤ (L:ℝ))
    nlinarith only [scaled,(div_le_iff₀ (pow_pos ha 3)).mp hL]
  have charge (i b) : 16*Fintype.card (Fin P.r)*((T i b).card+1) ≤ R.order i := by
    have h' : ((T i b).card:ℝ) ≤ 6*P.r+2 := by exact_mod_cast bound i b
    have hell : (L:ℝ) ≤ R.order i := by exact_mod_cast hR.2.1 i
    have rel : 16*(P.r:ℝ)*((T i b).card+1) ≤ R.order i := by
      nlinarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg P.r (α:=ℝ)),r2,order,hell]
    rw [Fintype.card_fin]
    exact_mod_cast rel
  letI : Nonempty (Fin P.r) := ⟨⟨0,hP.1⟩⟩
  obtain ⟨s,hr,hc,hs⟩ := ordinary_free_orders R.order fault (fun i b => (T i b).card) m mpos
    (by rw [← fs,Fintype.card_fin,size]; exact hR.2.2.1) hf charge
  exact ⟨z,out,s,hr,fun b => (hc b).trans (same b).symm,by simpa using hs,hz,
    fun i b => ⟨by simpa only [T,hcnt i b] using par i b,bound i b⟩,hloc,hdis,hout,hedge⟩

end
end DenseVTSpanning
