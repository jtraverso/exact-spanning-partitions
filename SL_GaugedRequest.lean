module

public import SL_BlockDefects
public import SL_ConnectorGauge
public import SL_QuotientColumns

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

def requestBlockEnds {n t : ℕ} (P : Partition n) (R : Request n t) (i : Fin t)
    (b : Fin P.r) : ℤ := match R.ends i with
  | none => 0
  | some (u,v) => (if b=P.block u then Sign (P.side u) else 0) +
      (if b=P.block v then Sign (P.side v) else 0)

theorem request_block_ends_norm {n t : ℕ} (P : Partition n) (R : Request n t) (i : Fin t) :
    (∑ b, |requestBlockEnds P R i b|) ≤ 2 := by
  cases he : R.ends i with
  | none => simp [requestBlockEnds,he]
  | some p =>
    rcases p with ⟨u,v⟩
    let ends (_ : Unit) (d : Bool) := if d then P.block v else P.block u
    let sign (_ : Unit) (d : Bool) := if d then Sign (P.side v) else Sign (P.side u)
    have hn := quotient_column_norm ends sign (by
      intro _ d
      cases d <;> cases hu : P.side u <;> cases hv : P.side v <;> norm_num [sign,Sign,hu,hv]) ()
    simpa [requestBlockEnds,he,quotientSignedColumn,ends,sign] using hn

theorem surviving_imbalance_parity {n : ℕ} (F : Finset (V n)) (s : V n → Bool) :
    Imbalance F s % 2 = ((n - F.card : ℕ) : ℤ)%2 := by
  let A := Finset.univ \ F
  let B := A.filter (fun u => s u = false)
  have point (u : V n) : (if u ∈ F then 0 else Sign (s u)) =
      (if u ∈ A then (1:ℤ) else 0)-2*(if u ∈ B then 1 else 0) := by
    by_cases h : u ∈ F <;> cases he : s u <;> simp [A,B,h,he,Sign]
  have ha : A.card = n - F.card := by simp [A,Finset.card_sdiff_of_subset]
  have hh : Imbalance F s = (A.card : ℤ)-2*(B.card:ℤ) := by
    unfold Imbalance
    simp_rw [point]
    simp [Finset.sum_sub_distrib,← Finset.mul_sum,mul_comm]
  rw [hh,ha]
  omega

/-- The signed data for a paired physical host in a prescribed gauge.
If the gauge is a global colouring each gauged row has the required terminal
total. In every gauge the native block sums, order parities and row bounds
are exact. The only allocation hypothesis is total capacity for fault moves. -/
theorem paired_gauged_request {n t L : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    {P : Partition n} {F : Finset (V n)} {R : Request n t}
    (hP : Admissible α G P) (hp : P.paired = true) (hR : Compatible G F L R)
    (o : Fin P.r) (σ : Fin P.r → ℤ) (hσ : ∀ b, σ b = 1 ∨ σ b = -1)
    (cap : Fin t → ℕ) (hcap : 2*F.card+1 ≤ ∑ i, cap i) :
    let keep := fun b => decide (σ b = 1)
    let s := connectorGaugeColour P keep
    ∃ h : Fin t → Fin P.r → ℤ,
      (∀ b, ∑ i, h i b = blockFaultDefect P F P.side b) ∧ ∀ i,
      (∑ b, |h i b|)%2 = (R.order i:ℤ)%2 ∧ (∑ b, |h i b|) ≤ 1+2*(cap i:ℤ) ∧
      (Colouring G s → 2*(∑ b, σ b*h i b) = EndpointSign R s i) := by
  intro keep s
  have hsign (u : V n) : Sign (s u) = σ (P.block u) * Sign (P.side u) := by
    rcases hσ (P.block u) with h|h <;> cases he : P.side u <;>
      simp [s,connectorGaugeColour,keep,h,he,Sign]
  have hfull : ∑ u, Sign (s u) = 0 := by
    convert paired_gauge_total_sign hP hp (fun b => !(keep b)) using 1
    apply Finset.sum_congr rfl
    intro u _
    cases hu : P.side u <;> cases hb : keep (P.block u) <;> simp [s,connectorGaugeColour,hu,hb]
  let δ := blockFaultDefect P F s
  have hd := block_fault_defect_total P F s hfull
  have hnorm := block_fault_defect_norm P F s
  change (∑ b, δ b) = Imbalance F s at hd
  change (∑ b, (δ b).natAbs) ≤ F.card at hnorm
  have rhs : ∀ b, σ b*δ b = blockFaultDefect P F P.side b := by
    intro b
    dsimp only [δ,blockFaultDefect]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases he : P.block u = b
    · rcases hσ b with h|h <;> simp [he,hsign,h]
    · simp [he]
  have aux : ∃ H : Fin t → Fin P.r → ℤ, (∀ b, ∑ i, H i b = δ b) ∧ ∀ i,
      (∑ b, |H i b|)%2 = (R.order i:ℤ)%2 ∧ (∑ b, |H i b|) ≤ 1+2*(cap i:ℤ) ∧
      (Colouring G s → 2*(∑ b, H i b) = EndpointSign R s i) := by
    by_cases hc : Colouring G s
    · obtain ⟨H,HB,HI⟩ := bipartite_request_signed_allocation hR s hc o δ cap hd (by omega)
      exact ⟨H,HB,fun i => ⟨(HI i).2.1,(HI i).2.2,fun _ => (HI i).1⟩⟩
    · have horder : (∑ i, R.order i) = n-F.card := by have hh := hR.2.2.1; omega
      obtain ⟨H,HB,HI⟩ := uncoloured_request_signed_allocation o R.order δ cap
        (by rw [hd,surviving_imbalance_parity,horder]) (by omega)
      exact ⟨H,HB,fun i => ⟨(HI i).1,(HI i).2,fun h => (hc h).elim⟩⟩
  obtain ⟨H,HB,HI⟩ := aux
  refine ⟨fun i b => σ b*H i b,?_,?_⟩
  · intro b
    rw [← Finset.mul_sum,HB,rhs]
  · intro i
    have absH : ∀ b, |σ b * H i b| = |H i b| := by
      intro b; rcases hσ b with h|h <;> simp [h]
    have undo : ∀ b, σ b*(σ b*H i b) = H i b := by
      intro b; rcases hσ b with h|h <;> simp [h]
    simpa only [absH,undo] using HI i

end
end DenseVTSpanning
