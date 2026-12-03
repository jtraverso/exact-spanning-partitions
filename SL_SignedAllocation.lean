module

public import SL_RoundTransport

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Fill demands within any finite set of row capacities, allowing unused
slots. The zero-total case is included. -/
theorem allocate_within_capacities {I B : Type*} [Fintype I] [Fintype B]
    (cap : I → ℕ) (need : B → ℕ) (h : (∑ b, need b) ≤ ∑ i, cap i) :
    ∃ U : I → B → ℕ, (∀ b, ∑ i, U i b = need b) ∧ (∀ i, (∑ b, U i b) ≤ cap i) := by
  classical
  let M := ∑ i, cap i
  by_cases hz : M = 0
  · refine ⟨fun _ _ => 0,?_,by simp⟩
    intro b
    have hb := Finset.single_le_sum (fun j _ => Nat.zero_le (need j)) (Finset.mem_univ b)
    change (∑ b, need b) ≤ M at h
    simp only [Finset.sum_const_zero]
    omega
  let c : Option B → ℕ := fun b => b.elim (M-∑ j, need j) need
  have hc : ∑ b, c b = M := by
    rw [Fintype.sum_option]
    change M - (∑ b, need b) + (∑ b, need b) = M
    exact Nat.sub_add_cancel h
  obtain ⟨U,hrow,hcol,_⟩ := proportional_transport_margins cap c M (Nat.pos_of_ne_zero hz) rfl hc
  refine ⟨fun i b => U i (some b),fun b => hcol (some b),?_⟩
  intro i
  have hi := hrow i
  rw [Fintype.sum_option] at hi
  change (∑ b, U i (some b)) ≤ cap i
  omega

private def directedCount (z : ℤ) (k : ℕ) : ℤ := if 0 ≤ z then (k:ℤ) else -(k:ℤ)

private theorem directed_abs (z : ℤ) (k : ℕ) : |directedCount z k| = (k:ℤ) := by
  unfold directedCount
  split <;> simp

private theorem directed_total {I : Type*} [Fintype I] (z : ℤ) (v : I → ℕ)
    (h : ∑ i, v i = z.natAbs) : ∑ i, directedCount z (v i) = z := by
  have hc : (∑ i, (v i : ℤ)) = (z.natAbs : ℤ) := by exact_mod_cast h
  by_cases hz : 0 ≤ z
  · simp only [directedCount, if_pos hz,hc]
    cases z <;> simp_all <;> omega
  · simp only [directedCount, if_neg hz,Finset.sum_neg_distrib,hc]
    cases z <;> simp_all <;> omega

/-- A signed demand on the blocks can be disaggregated across layers with
a bound on each layer's L1 norm. Each ordinary token transfers one signed
unit between a block and the root. An exceptional token at the root
changes a layer total by two. Both kinds consume one slot. -/
theorem disaggregate_signed_demands {I B : Type*} [Fintype I] [Fintype B]
    (root : B) (δ : B → ℤ) (base : I → ℤ) (Q : ℤ) (cap : I → ℕ)
    (htotal : (∑ i, base i) + 2*Q = ∑ b, δ b)
    (hroom : Q.natAbs + (∑ b, (δ b).natAbs) ≤ ∑ i, cap i) :
    ∃ (h : I → B → ℤ) (q : I → ℤ),
      (∀ b, ∑ i, h i b = δ b) ∧ (∑ i, q i) = Q ∧
      (∀ i, ∑ b, h i b = base i + 2*q i) ∧
      (∀ i, (∑ b, |h i b|) ≤ |base i| + 2*(cap i:ℤ)) ∧
      (∀ i, Q = 0 → q i = 0) := by
  classical
  let need : Option B → ℕ := fun b => b.elim Q.natAbs (fun j => (δ j).natAbs)
  have hf : (∑ b, need b) ≤ ∑ i, cap i := by
    rw [Fintype.sum_option]
    exact hroom
  obtain ⟨U,hcol,hrow⟩ := allocate_within_capacities cap need hf
  let V (i : I) (b : B) := directedCount (δ b) (U i (some b))
  let q (i : I) := directedCount Q (U i none)
  have vcol (b : B) : ∑ i, V i b = δ b := directed_total _ _ (hcol (some b))
  have qsum : ∑ i, q i = Q := directed_total _ _ (hcol none)
  let shift (i : I) := base i + 2*q i - ∑ b, V i b
  let h (i : I) (b : B) := V i b + if b = root then shift i else 0
  have shiftSum : ∑ i, shift i = 0 := by
    simp only [shift,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,qsum]
    rw [Finset.sum_comm (f := fun i b => V i b)]
    simp_rw [vcol]
    omega
  refine ⟨h,q,?_,qsum,?_,?_,?_⟩
  · intro b
    by_cases hb : b = root <;> simp [h,hb,Finset.sum_add_distrib,shiftSum,vcol]
  · intro i
    simp [h,Finset.sum_add_distrib,shift]
  · intro i
    let w := ∑ b, |V i b|
    have vabs : |∑ b, V i b| ≤ w := Finset.abs_sum_le_sum_abs _ _
    have sa : |shift i| ≤ |base i|+2*|q i|+w := by
      have h₁ := abs_sub (base i + 2*q i) (∑ b, V i b)
      have h₂ := abs_add_le (base i) (2*q i)
      rw [abs_mul] at h₂
      norm_num at h₂
      linarith only [h₁,h₂,vabs]
    have ri := hrow i
    rw [Fintype.sum_option] at ri
    have rc : (U i none : ℤ) + ∑ b, (U i (some b):ℤ) ≤ (cap i:ℤ) := by exact_mod_cast ri
    have wval : w = ∑ b, (U i (some b):ℤ) := by simp only [w,V,directed_abs]
    have qb : |q i| = (U i none : ℤ) := directed_abs _ _
    have all : (∑ b, |h i b|) ≤ w + |shift i| := by
      calc
        _ ≤ ∑ b, (|V i b| + |if b = root then shift i else 0|) :=
          Finset.sum_le_sum fun b _ => abs_add_le _ _
        _ = w + |shift i| := by simp [w,Finset.sum_add_distrib,apply_ite abs]
    linarith only [all,sa,wval,qb,rc]
  · intro i hz
    have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (U j none)) (Finset.mem_univ i)
    have hu := hcol none
    change (∑ j, U j none) = Q.natAbs at hu
    rw [hz] at hu
    have : U i none = 0 := by simp_all
    simp [q,directedCount,this]

end
end DenseVTSpanning
