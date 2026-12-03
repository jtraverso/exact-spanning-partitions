module

public import SL_SignedAllocation
public import SL_F03Statements

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- In a proper global colouring a compatible path contributes half its
endpoint sign sum, and a cycle contributes zero. This gives a row seed
with the requested parity, with absolute value at most one. -/
theorem compatible_bipartite_seeds {n t L : ℕ} {G : SimpleGraph (V n)}
    {F : Finset (V n)} {R : Request n t} (hR : Compatible G F L R)
    (s : V n → Bool) (hs : Colouring G s) :
    ∃ e : Fin t → ℤ, (∀ i, 2*e i = EndpointSign R s i ∧ |e i| ≤ 1 ∧
      e i % 2 = (R.order i : ℤ) % 2) ∧ ∑ i, e i = Imbalance F s := by
  obtain ⟨hpar,heq⟩ := hR.2.2.2.2.2 s hs
  let e i := EndpointSign R s i / 2
  have step (i : Fin t) : 2*e i = EndpointSign R s i ∧ |e i| ≤ 1 ∧
      e i % 2 = (R.order i : ℤ) % 2 := by
    have hi := hpar i
    cases he : R.ends i with
    | none =>
      simp [e,EndpointSign,he] at hi ⊢
      omega
    | some p =>
      rcases p with ⟨u,v⟩
      cases hu : s u <;> cases hv : s v <;>
        simp [e,EndpointSign,he,hu,hv,Sign] at hi ⊢ <;> omega
  refine ⟨e,step,?_⟩
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin t)) = Finset.univ)
    (fun i _ => (step i).1)
  rw [← Finset.mul_sum,heq] at h
  omega

/-- For arbitrary prescribed orders, split the odd rows into two groups
of cardinalities differing by at most one. The signed seeds have norm at
most one and the total seed is exactly the parity of the total order. -/
theorem balanced_order_parity_seeds {I : Type*} [Fintype I] (ell : I → ℕ) :
    ∃ e : I → ℤ, (∀ i, |e i| ≤ 1 ∧ e i % 2 = (ell i : ℤ)%2) ∧
      (∑ i, e i) = ((∑ i, ell i : ℕ) : ℤ)%2 := by
  classical
  let S := Finset.univ.filter (fun i => ell i % 2 = 1)
  obtain ⟨D,hDS,hcard⟩ := Finset.exists_subset_card_eq
    (show S.card/2 ≤ S.card by omega)
  let e (i : I) : ℤ := (if i ∈ S then 1 else 0) - 2*(if i ∈ D then 1 else 0)
  have point (i : I) : |e i| ≤ 1 ∧ e i % 2 = (ell i : ℤ)%2 := by
    by_cases hd : i ∈ D
    · have hs := hDS hd
      have hh := (Finset.mem_filter.mp hs).2
      simp [e,hs,hd] <;> omega
    · by_cases hs : i ∈ S
      · have hh := (Finset.mem_filter.mp hs).2
        simp [e,hs,hd] <;> omega
      · have hh : ell i % 2 ≠ 1 := fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        simp [e,hs,hd] <;> omega
  have elt (i : I) : ell i = 2*(ell i/2) + if i ∈ S then 1 else 0 := by
    by_cases h : ell i % 2 = 1 <;> simp [S,h] <;> omega
  have total : (∑ i, ell i) = 2*(∑ i, ell i/2) + S.card := by
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset I) = Finset.univ) (fun i _ => elt i)
    simpa [Finset.sum_add_distrib,← Finset.mul_sum] using h
  refine ⟨e,point,?_⟩
  have hsum : (∑ i, e i) = (S.card : ℤ) - 2*(D.card : ℤ) := by
    simp [e,Finset.sum_sub_distrib,← Finset.mul_sum,mul_comm]
  omega

private theorem signed_abs_parity {B : Type*} [Fintype B] (v : B → ℤ) :
    (∑ b, |v b|)%2 = (∑ b, v b)%2 := by
  classical
  suffices h : ∀ U : Finset B, (∑ b ∈ U, |v b|)%2 = (∑ b ∈ U, v b)%2 from h Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    by_cases hv : 0 ≤ v a
    · rw [abs_of_nonneg hv]; omega
    · rw [abs_of_neg (lt_of_not_ge hv)]; omega

/-- The balanced-colouring branch of signed demand allocation, with the
actual path and cycle requests as row input. Each row has its prescribed
order parity and signed total, and each block's prescribed defect is met. -/
theorem bipartite_request_signed_allocation {n t L : ℕ} {G : SimpleGraph (V n)}
    {F : Finset (V n)} {R : Request n t} (hR : Compatible G F L R)
    (s : V n → Bool) (hs : Colouring G s)
    {B : Type*} [Fintype B] (root : B) (δ : B → ℤ) (cap : Fin t → ℕ)
    (hδ : ∑ b, δ b = Imbalance F s) (hcap : (∑ b, (δ b).natAbs) ≤ ∑ i, cap i) :
    ∃ h : Fin t → B → ℤ, (∀ b, ∑ i, h i b = δ b) ∧ ∀ i,
      2*(∑ b, h i b) = EndpointSign R s i ∧
      (∑ b, |h i b|)%2 = (R.order i:ℤ)%2 ∧ (∑ b, |h i b|) ≤ 1+2*(cap i:ℤ) := by
  obtain ⟨e,he,ht⟩ := compatible_bipartite_seeds hR s hs
  obtain ⟨h,q,hc,_,hr,hbound,hz⟩ :=
    disaggregate_signed_demands root δ e 0 cap (by simp [ht,hδ]) (by simpa using hcap)
  refine ⟨h,hc,?_⟩
  intro i
  have hi : ∑ b, h i b = e i := by simpa [hz i rfl] using hr i
  refine ⟨by rw [hi]; exact (he i).1,?_,?_⟩
  · rw [signed_abs_parity,hi]; exact (he i).2.2
  · linarith only [hbound i,(he i).2.1]

/-- Without a global colouring the sole lattice condition is parity of the
total signed defect. An allowance of two tokens per unit defect plus one
suffices, also when the set of odd orders is empty. -/
theorem uncoloured_request_signed_allocation {I B : Type*} [Fintype I] [Fintype B]
    (root : B) (ell : I → ℕ) (δ : B → ℤ) (cap : I → ℕ)
    (hpar : (∑ b, δ b)%2 = ((∑ i, ell i : ℕ) : ℤ)%2)
    (hcap : 2*(∑ b, (δ b).natAbs)+1 ≤ ∑ i, cap i) :
    ∃ h : I → B → ℤ, (∀ b, ∑ i, h i b = δ b) ∧ ∀ i,
      (∑ b, |h i b|)%2 = (ell i:ℤ)%2 ∧ (∑ b, |h i b|) ≤ 1+2*(cap i:ℤ) := by
  obtain ⟨e,he,ht⟩ := balanced_order_parity_seeds ell
  let Q := (∑ b, δ b)/2
  have eqn : (∑ i, e i) + 2*Q = ∑ b, δ b := by dsimp only [Q]; omega
  have hcast (z : ℤ) : (z.natAbs : ℤ) = |z|  := by
    cases z with
    | ofNat n => simp
    | negSucc n =>
      rw [abs_of_neg (by omega)]
      simp <;> omega
  have hA : |∑ b, δ b| ≤ ((∑ b, (δ b).natAbs : ℕ) : ℤ) := by
    simpa only [Nat.cast_sum,hcast] using Finset.abs_sum_le_sum_abs δ Finset.univ
  have bound : Q.natAbs ≤ (∑ b, (δ b).natAbs) + 1 := by
    have bl := abs_le.mp hA
    have hQ := hcast Q
    rw [abs_le] at hA
    have hu : |Q| ≤ (↑(∑ b, (δ b).natAbs) : ℤ)+1 := by
      apply abs_le.mpr
      dsimp only [Q]
      constructor <;> omega
    omega
  obtain ⟨h,q,hc,_,hr,hbound,_⟩ := disaggregate_signed_demands root δ e Q cap eqn (by omega)
  refine ⟨h,hc,?_⟩
  intro i
  rw [signed_abs_parity,hr]
  exact ⟨by have hp := (he i).2; omega, by linarith only [hbound i,(he i).1]⟩

end
end DenseVTSpanning
