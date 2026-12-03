module

public import SL_PhysicalConnectorTypes
public import SL_QuotientTree

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Number of ends of a physical connector type in a given coarse block. -/
def ordinaryConnectorIncidence {n : ℕ} (G : SimpleGraph (V n)) (P : Partition n)
    (e : PhysicalConnectorType G P) (b : Fin P.r) : ℕ :=
  (if b = physicalConnectorEnds G P e false then 1 else 0) +
  (if b = physicalConnectorEnds G P e true then 1 else 0)

/-- Number of original path terminals in a coarse block and layer. -/
def ordinaryRequestBlockEnds {n t : ℕ} (P : Partition n) (R : Request n t)
    (i : Fin t) (b : Fin P.r) : ℕ := match R.ends i with
  | none => 0
  | some (u,v) => (if b = P.block u then 1 else 0) + (if b = P.block v then 1 else 0)

private theorem connector_endpoint_parity (A B : Prop) [Decidable A] [Decidable B]
    (m : ℕ) (c s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : (m:ℤ) = 2*c + ((if B then s else 0) - (if A then 1 else 0))) :
    (m + ((if A then 1 else 0) + (if B then 1 else 0))) % 2 = 0 := by
  by_cases hA : A <;> by_cases hB : B <;> rcases hs with h|h <;>
    simp only [hA,hB,if_true,if_false,h] at he ⊢ <;> omega

private theorem ordinary_path_connector_counts {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    {P : Partition n} (hG : Host α G) (hP : Admissible α G P) (a b : Fin P.r) :
    ∃ z : PhysicalConnectorType G P → ℕ, (∀ e, 2 ≤ z e ∧ z e ≤ 3) ∧
      ∀ j, ((∑ e, z e * ordinaryConnectorIncidence G P e j) +
        ((if j = a then 1 else 0) + (if j = b then 1 else 0))) % 2 = 0 := by
  let ends := physicalConnectorEnds G P
  let signs (_ : PhysicalConnectorType G P) (_ : Bool) : ℤ := 1
  obtain ⟨σ,U,hσ,hU,hflow⟩ := connected_signed_unit_transfers ends signs
    (fun _ _ => Or.inl rfl) a (physical_connector_cut_crossing hG hP a)
  let z (e : PhysicalConnectorType G P) : ℕ := if U b e = 0 then 2 else 3
  let k (e : PhysicalConnectorType G P) : ℤ := if U b e < 0 then 2 else 1
  have splitFlow (e) : (z e : ℤ) = 2*k e + U b e := by
    have h := abs_le.mp (hU b e)
    by_cases he : U b e = 0 <;> by_cases hn : U b e < 0 <;> simp [z,k,he,hn] <;> omega
  refine ⟨z,fun e => by by_cases he : U b e = 0 <;> simp [z,he],?_⟩
  intro j
  have col (e) : (ordinaryConnectorIncidence G P e j : ℤ) =
      quotientSignedColumn ends signs e j := by
    unfold ordinaryConnectorIncidence quotientSignedColumn
    dsimp only [ends,signs]
    split_ifs <;> norm_num
  have total : ((∑ e, z e * ordinaryConnectorIncidence G P e j : ℕ) : ℤ) =
      2 * (∑ e, k e * quotientSignedColumn ends signs e j) +
        ((if j=b then σ b else 0) - (if j=a then 1 else 0)) := by
    push_cast
    simp_rw [splitFlow,col,add_mul,mul_assoc]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hflow b j]
  exact connector_endpoint_parity (j = a) (j = b) _ _ _ (hσ b) total

/-- Underlying coarse connector table for an ordinary request. Double each
type on cycle layers. On path layers add a parity correction between the
endpoint blocks. The entire connected physical support is present and every
type is used at most three times per layer, also for a one-block quotient. -/
theorem ordinary_request_connector_counts {n t : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    {P : Partition n} (hG : Host α G) (hP : Admissible α G P) (R : Request n t) :
    ∃ z : Fin t → PhysicalConnectorType G P → ℕ,
      (∀ i e, 2 ≤ z i e ∧ z i e ≤ 3) ∧ (∀ e, (∑ i, z i e) ≤ 3*t) ∧
      (∀ i, R.ends i = none → ∀ e, z i e = 2) ∧
      ∀ i b, ((∑ e, z i e * ordinaryConnectorIncidence G P e b) +
        ordinaryRequestBlockEnds P R i b) % 2 = 0 := by
  have row (i : Fin t) : ∃ z : PhysicalConnectorType G P → ℕ,
      (∀ e, 2 ≤ z e ∧ z e ≤ 3) ∧ (R.ends i = none → ∀ e, z e = 2) ∧
      ∀ b, ((∑ e, z e * ordinaryConnectorIncidence G P e b) +
        ordinaryRequestBlockEnds P R i b) % 2 = 0 := by
    cases he : R.ends i with
    | none =>
      refine ⟨fun _ => 2,fun _ => by norm_num,fun _ _ => rfl,?_⟩
      intro b
      simp [ordinaryRequestBlockEnds,he,← Finset.mul_sum]
    | some p =>
      obtain ⟨u,v⟩ := p
      obtain ⟨z,hz,hpar⟩ := ordinary_path_connector_counts hG hP (P.block u) (P.block v)
      exact ⟨z,hz,by simp,fun b => by simpa [ordinaryRequestBlockEnds,he] using hpar b⟩
  choose z hrow using row
  refine ⟨z,fun i => (hrow i).1,?_,fun i => (hrow i).2.1,fun i => (hrow i).2.2⟩
  intro e
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin t) _ => ((hrow i).1 e).2)
  simpa [nsmul_eq_mul,Nat.mul_comm] using h

end
end DenseVTSpanning
