module

public import SL_OrdinaryPlan
public import SL_RealizePhysicalTypes

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

private theorem ordinary_physical_cell {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    (hp : P.paired = false) (e : PhysicalConnectorType G P) (d : Bool) :
    physicalConnectorCell G P e d = (physicalConnectorEnds G P e d,false) := by
  obtain ⟨x,y,hx,hy,_,_⟩ := physical_connector_type_supported G P e
  apply Prod.ext
  · rfl
  change (physicalConnectorCell G P e d).2 = false
  cases d with
  | false => rw [← hx]; simp [connectorCell,hp]
  | true => rw [← hy]; simp [connectorCell,hp]

private theorem ordinary_type_fiber_card {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    (hp : P.paired = false) (b : Fin P.r) (d : Bool) :
    (Finset.univ.filter (fun e : PhysicalConnectorType G P => b = physicalConnectorEnds G P e d)).card ≤ P.r := by
  let ends := physicalConnectorEnds G P
  let S := Finset.univ.filter (fun e => b = ends e d)
  change S.card ≤ P.r
  suffices h : S.card ≤ (Finset.univ : Finset (Fin P.r)).card by simpa using h
  apply Finset.card_le_card_of_injOn (fun e => ends e (!d)) (fun _ _ => Finset.mem_univ _)
  intro e he f hf h
  have same : ends e d = ends f d := ((Finset.mem_filter.mp he).2).symm.trans (Finset.mem_filter.mp hf).2
  have cell (c : Bool) (eq : ends e c = ends f c) :
      physicalConnectorCell G P e c = physicalConnectorCell G P f c := by
    rw [ordinary_physical_cell hp e c,ordinary_physical_cell hp f c]
    exact congrArg (fun b : Fin P.r => (b,false)) eq
  apply physical_type_pair_injective G P
  cases d with
  | false => exact Prod.ext (cell false same) (cell true h)
  | true => exact Prod.ext (cell false h) (cell true same)

/-- In an ordinary block, a family with at most M copies per type uses at
most 2rM connector ends in that block. This counts both end orientations. -/
theorem ordinary_block_connector_load {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    (hp : P.paired = false) (z : PhysicalConnectorType G P → ℕ) (M : ℕ)
    (bound : ∀ e, z e ≤ M) (b : Fin P.r) :
    (∑ e, z e * ordinaryConnectorIncidence G P e b) ≤ 2*P.r*M := by
  let ends := physicalConnectorEnds G P
  have oriented (d : Bool) :
      (∑ e, z e * (if b = ends e d then 1 else 0)) ≤ P.r*M := by
    let S := Finset.univ.filter (fun e => b = ends e d)
    have card : S.card ≤ P.r := ordinary_type_fiber_card hp b d
    calc
      (∑ e, z e * (if b = ends e d then 1 else 0)) = ∑ e ∈ S, z e := by
        simp [S,Finset.sum_filter,mul_ite]
      _ ≤ ∑ _e ∈ S, M := Finset.sum_le_sum (fun e _ => bound e)
      _ = S.card*M := by simp [nsmul_eq_mul]
      _ ≤ P.r*M := Nat.mul_le_mul_right M card
  have hf := oriented false
  have ht := oriented true
  change (∑ e, z e * ((if b = ends e false then 1 else 0) +
    (if b = ends e true then 1 else 0))) ≤ _
  simp_rw [mul_add,Finset.sum_add_distrib]
  nlinarith only [hf,ht]

/-- Uniform per-layer bound for the exact terminal count, including path
terminals. A single-block cycle's auxiliary closing edge is a separate reservation. -/
theorem ordinary_layer_terminal_load {n t : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    (hp : P.paired = false) (R : Request n t) (i : Fin t) (b : Fin P.r)
    (z : PhysicalConnectorType G P → ℕ) (bound : ∀ e, z e ≤ 3) :
    (∑ e, z e * ordinaryConnectorIncidence G P e b) + ordinaryRequestBlockEnds P R i b ≤ 6*P.r+2 := by
  have h := ordinary_block_connector_load hp z 3 bound b
  have ht : ordinaryRequestBlockEnds P R i b ≤ 2 := by
    cases he : R.ends i with
    | none => simp [ordinaryRequestBlockEnds,he]
    | some p =>
      obtain ⟨u,v⟩ := p
      simp only [ordinaryRequestBlockEnds,he]
      split_ifs <;> decide
  omega

/-- Every block in a multi-block quotient receives at least two connector
ends per layer from the full-support table. -/
theorem multi_block_connector_load_pos {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    {P : Partition n} (hG : Host α G) (hP : Admissible α G P) (hr : 1 < P.r)
    (z : PhysicalConnectorType G P → ℕ) (lower : ∀ e, 2 ≤ z e) (b : Fin P.r) :
    2 ≤ ∑ e, z e * ordinaryConnectorIncidence G P e b := by
  have proper : ({b} : Finset (Fin P.r)) ≠ Finset.univ := by
    intro he
    have hc := congrArg Finset.card he
    simp at hc
    omega
  obtain ⟨e,d,hin,_⟩ := physical_connector_cut_crossing hG hP b {b} (Finset.mem_singleton_self b) proper
  have he : physicalConnectorEnds G P e d = b := Finset.mem_singleton.mp hin
  have hi : 1 ≤ ordinaryConnectorIncidence G P e b := by
    cases d <;> simp [ordinaryConnectorIncidence,he]
  have htwo : 2 ≤ z e * ordinaryConnectorIncidence G P e b := by
    simpa using Nat.mul_le_mul (lower e) hi
  exact htwo.trans (Finset.single_le_sum (fun f _ => Nat.zero_le (z f * ordinaryConnectorIncidence G P f b))
    (Finset.mem_univ e))

/-- In an ordinary one-block host every edge is internal, so a cycle
layer with no original terminals needs a separate internal closure. -/
theorem ordinary_one_block_no_connector {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    (hp : P.paired = false) (hr : P.r = 1) : IsEmpty (PhysicalConnectorType G P) := by
  constructor
  intro e
  obtain ⟨x,y,_,_,_,hni⟩ := physical_connector_type_supported G P e
  apply hni
  refine ⟨Fin.ext ?_,fun he => by simp [hp] at he⟩
  have hx := (P.block x).isLt
  have hy := (P.block y).isLt
  omega

end
end DenseVTSpanning
