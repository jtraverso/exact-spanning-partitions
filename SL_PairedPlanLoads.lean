module

public import SL_OrdinaryPlan
public import SL_RealizePhysicalTypes

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

private theorem physical_type_block_fiber_card {n : ℕ} {G : SimpleGraph (V n)}
    {P : Partition n} (b : Fin P.r) (d : Bool) :
    (Finset.univ.filter (fun e : PhysicalConnectorType G P => b = physicalConnectorEnds G P e d)).card ≤ 4*P.r := by
  let cell := physicalConnectorCell G P
  let S := Finset.univ.filter (fun e => b = (cell e d).1)
  let encode (e : PhysicalConnectorType G P) := ((cell e d).2, cell e (!d))
  change S.card ≤ _
  suffices h : S.card ≤ (Finset.univ : Finset (Bool × (Fin P.r × Bool))).card by
    have hc : (Finset.univ : Finset (Bool × (Fin P.r × Bool))).card = 4*P.r := by simp <;> ring
    exact h.trans_eq hc
  apply Finset.card_le_card_of_injOn encode (fun _ _ => Finset.mem_univ _)
  intro e he f hf h
  have hb : (cell e d).1 = (cell f d).1 :=
    ((Finset.mem_filter.mp he).2).symm.trans (Finset.mem_filter.mp hf).2
  have h₁ : cell e d = cell f d := Prod.ext hb (congrArg Prod.fst h)
  have h₂ : cell e (!d) = cell f (!d) := congrArg Prod.snd h
  apply physical_type_pair_injective G P
  cases d with
  | false => exact Prod.ext h₁ h₂
  | true => exact Prod.ext h₂ h₁

/-- In either geometry, a coarse block receives at most 8rM connector ends
when M is the maximum demand per physical type. Both fine sides, both
orientations and both ends of each loop are counted. -/
theorem physical_block_connector_load {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    (z : PhysicalConnectorType G P → ℕ) (M : ℕ) (bound : ∀ e, z e ≤ M) (b : Fin P.r) :
    (∑ e, z e * ordinaryConnectorIncidence G P e b) ≤ 8*P.r*M := by
  let ends := physicalConnectorEnds G P
  have oriented (d : Bool) :
      (∑ e, z e * (if b = ends e d then 1 else 0)) ≤ 4*P.r*M := by
    let S := Finset.univ.filter (fun e => b = ends e d)
    have card : S.card ≤ 4*P.r := physical_type_block_fiber_card b d
    calc
      (∑ e, z e * (if b = ends e d then 1 else 0)) = ∑ e ∈ S, z e := by
        simp [S,Finset.sum_filter,mul_ite]
      _ ≤ ∑ _e ∈ S, M := Finset.sum_le_sum (fun e _ => bound e)
      _ = S.card*M := by simp [nsmul_eq_mul]
      _ ≤ 4*P.r*M := Nat.mul_le_mul_right M card
  have hf := oriented false
  have ht := oriented true
  change (∑ e, z e * ((if b = ends e false then 1 else 0) +
    (if b = ends e true then 1 else 0))) ≤ _
  simp_rw [mul_add,Finset.sum_add_distrib]
  nlinarith only [hf,ht]

/-- Aggregate per-block reserve follows directly from the global budget of
each physical type, without charging the row budget of each fault twice. -/
theorem physical_block_connector_total_load {n t : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    (z : Fin t → PhysicalConnectorType G P → ℕ) (M : ℕ) (bound : ∀ e, ∑ i, z i e ≤ M)
    (b : Fin P.r) :
    (∑ i, ∑ e, z i e * ordinaryConnectorIncidence G P e b) ≤ 8*P.r*M := by
  rw [Finset.sum_comm]
  simpa only [Finset.sum_mul] using
    physical_block_connector_load (fun e => ∑ i, z i e) M bound b

end
end DenseVTSpanning
