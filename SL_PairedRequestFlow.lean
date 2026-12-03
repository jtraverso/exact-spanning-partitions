module

public import SL_PhysicalGaugedColumns
public import SL_QuotientTree
public import SL_BoundedSignedFlow
public import SL_GaugedRequest

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- From a compatible request on the actual paired partition, obtain signed
block orders and positive counts on every available unordered connector type.
Both the per-row load and every column coefficient are bounded independently
of the number of blocks. -/
theorem paired_request_connector_counts {n t L : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    {P : Partition n} {F : Finset (V n)} {R : Request n t} (hG : Host α G)
    (hP : Admissible α G P) (hp : P.paired = true) (hR : Compatible G F L R)
    (cap : Fin t → ℕ) (hcap : 2*F.card+1 ≤ ∑ i, cap i) :
    ∃ (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ),
      (∀ b, ∑ i, h i b = blockFaultDefect P F P.side b) ∧ ∀ i,
      (∑ b, |h i b|)%2 = (R.order i:ℤ)%2 ∧ (∑ b, |h i b|) ≤ 1+2*(cap i:ℤ) ∧
      (∀ e, 0 < z i e ∧ (z i e : ℤ) ≤ 12*(∑ b, |h i b|)+13) ∧
      ∀ j, (∑ e, (z i e : ℤ)*quotientSignedColumn (physicalConnectorEnds G P)
        (physicalConnectorSigns G P) e j) = 2*h i j - requestBlockEnds P R i j := by
  let ends := physicalConnectorEnds G P
  let sg := physicalConnectorSigns G P
  let A := quotientSignedColumn ends sg
  let o : Fin P.r := ⟨0,hP.1⟩
  have hs (e) (b) : sg e b = 1 ∨ sg e b = -1 := by
    change Sign _ = 1 ∨ Sign _ = -1
    cases (physicalConnectorCell G P e b).2 <;> simp [Sign]
  obtain ⟨σ,U,hσ,hU,hunit⟩ := connected_signed_unit_transfers ends sg hs o (physical_connector_cut_crossing hG hP o)
  let keep b := decide (σ b=1)
  let s := connectorGaugeColour P keep
  have hsq (b) : σ b^2 = 1 := by rcases hσ b with h|h <;> rw [h] <;> norm_num
  have hbits (b) : Sign (keep b) = σ b := by rcases hσ b with h|h <;> simp [keep,h,Sign]
  have hvtx (u : V n) : σ (P.block u)*Sign (P.side u) = Sign (s u) := by
    rcases hσ (P.block u) with h|h <;> cases hb : P.side u <;> simp [s,connectorGaugeColour,keep,h,hb,Sign]
  have endsum (i : Fin t) : (∑ j, σ j * requestBlockEnds P R i j) = EndpointSign R s i := by
    cases he : R.ends i with
    | none => simp [he,requestBlockEnds,EndpointSign]
    | some p =>
      rcases p with ⟨u,v⟩
      simp [he,requestBlockEnds,EndpointSign,mul_add,Finset.sum_add_distrib,mul_ite,hvtx]
  have ep (i : Fin t) : ∃ w : ℤ, EndpointSign R s i = 2*w := by
    cases he : R.ends i with
    | none => exact ⟨0,by simp [he,EndpointSign]⟩
    | some p =>
      rcases p with ⟨u,v⟩
      refine ⟨EndpointSign R s i / 2,?_⟩
      cases h₁ : s u <;> cases h₂ : s v <;> norm_num [EndpointSign,he,h₁,h₂,Sign]
  obtain ⟨h,hB,hrow⟩ := paired_gauged_request hP hp hR o σ hσ cap hcap
  have flow (i : Fin t) : ∃ z : PhysicalConnectorType G P → ℕ,
      (∀ e, 0 < z e ∧ (z e:ℤ) ≤ 12*(∑ b, |h i b|)+13) ∧
      ∀ j, (∑ e, (z e:ℤ)*A e j) = 2*h i j - requestBlockEnds P R i j := by
    let v (b : Fin P.r) := 2*h i b - requestBlockEnds P R i b
    have val : (∑ b, σ b*v b) = 2*(∑ b, σ b*h i b) - EndpointSign R s i := by
      simp only [v,mul_sub,Finset.sum_sub_distrib,← endsum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    have colabs (e) : (∑ b, |A e b|) ≤ 2 :=
      quotient_column_norm ends sg (fun e b => by rcases hs e b with h|h <;> simp [h]) e
    have ex : (∑ j, σ j*v j)=0 ∨
        ((∃ e, (∑ j, σ j*A e j)=2 ∨ (∑ j, σ j*A e j)= -2) ∧
          ∃ w : ℤ, (∑ j, σ j*v j)=2*w) := by
      by_cases hc : Colouring G s
      · exact Or.inl (by rw [val,(hrow i).2.2 hc,sub_self])
      · have hn : ¬ ∀ e : PhysicalConnectorType G P, (∑ j, Sign (keep j)*A e j)=0 :=
          fun hz => hc ((physical_gauge_zero_iff_colouring hp keep).mp hz)
        push_neg at hn
        obtain ⟨e,he⟩ := hn
        have eval := physical_gauged_column_total keep e
        change (∑ j, Sign (keep j)*A e j) = _ at eval
        rw [eval] at he
        simp_rw [hbits] at eval
        obtain ⟨w,hw⟩ := ep i
        refine Or.inr ⟨⟨e,?_⟩,⟨(∑ b, σ b*h i b)-w,by rw [val,hw]; ring⟩⟩
        rw [eval]
        have dichotomy (b c : Bool) (hnz : Sign b + Sign c ≠ 0) :
            Sign b + Sign c = 2 ∨ Sign b + Sign c = -2 := by
          cases b <;> cases c <;> norm_num [Sign] at *
        exact dichotomy _ _ he
    obtain ⟨z,hz,hm⟩ := bounded_positive_signed_flow A σ o U hsq hU hunit
      (physical_connector_columns_sum_zero hG hP hp) colabs v ex
    have norm : (∑ j, |v j|) ≤ 2*(∑ j, |h i j|)+2 := by
      calc
        _ ≤ ∑ j, (|2*h i j| + |requestBlockEnds P R i j|) := Finset.sum_le_sum fun j _ => abs_sub _ _
        _ = 2*(∑ j, |h i j|) + ∑ j, |requestBlockEnds P R i j| := by
          simp only [abs_mul,Finset.sum_add_distrib,Finset.mul_sum]; norm_num
        _ ≤ _ := by linarith only [request_block_ends_norm P R i]
    exact ⟨z,fun e => ⟨(hz e).1,by linarith only [(hz e).2,norm]⟩,hm⟩
  choose z hz hflow using flow
  exact ⟨h,z,hB,fun i => ⟨(hrow i).1,(hrow i).2.1,hz i,hflow i⟩⟩

end
end DenseVTSpanning
