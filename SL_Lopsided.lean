module

public import Mathlib

@[expose] public section

/-! The asymmetric lopsided local lemma on a finite weighted probability space. -/

namespace DenseVTSpanning

open scoped BigOperators Classical

noncomputable section

/-- Total weight of atoms on which none of the events indexed by S occurs. -/
def avoidanceMass {Ω I : Type*} [Fintype Ω] (w : Ω → ℝ) (bad : I → Ω → Prop)
    (S : Finset I) : ℝ :=
  ∑ a, if ∀ j ∈ S, ¬ bad j a then w a else 0

/-- Total weight of atoms on which i occurs and all indices in S are avoided. -/
def jointAvoidanceMass {Ω I : Type*} [Fintype Ω] (w : Ω → ℝ) (bad : I → Ω → Prop)
    (i : I) (S : Finset I) : ℝ :=
  ∑ a, if bad i a ∧ ∀ j ∈ S, ¬ bad j a then w a else 0

/-- Multiply the one-event retention bounds while exposing the events in D. -/
private theorem extend_avoidance {I : Type*} [DecidableEq I]
    (A : Finset I → ℝ) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (S T : Finset I) (hT : T ⊆ S)
    (step : ∀ U ⊆ S, ∀ j ∈ S, j ∉ U → q j * A U ≤ A (insert j U))
    (D : Finset I) :
    D ⊆ S → Disjoint T D → (∏ j ∈ D, q j) * A T ≤ A (T ∪ D) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    intro hsub hdis
    have hjS := hsub (Finset.mem_insert_self j D)
    have hDS : D ⊆ S := fun a ha => hsub (Finset.mem_insert_of_mem ha)
    have hjT : j ∉ T := fun h => (Finset.disjoint_left.mp hdis) h (Finset.mem_insert_self j D)
    have hdis' : Disjoint T D := Finset.disjoint_left.mpr
      (fun a ha hb => (Finset.disjoint_left.mp hdis) ha (Finset.mem_insert_of_mem hb))
    have hu : T ∪ insert j D = insert j (T ∪ D) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [Finset.prod_insert hj, hu, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hDS hdis') (hq j)).trans
      (step (T ∪ D) (Finset.union_subset hT hDS) j hjS (by simp [hjT, hj]))

/-- Removing the neighbours from a conditioning set uses only bounds for its
proper subsets. No conditional probability or division by a zero mass occurs. -/
private theorem lopsided_retention {I : Type*} [DecidableEq I]
    (A : Finset I → ℝ) (B : I → Finset I → ℝ) (N : I → Finset I) (p x : I → ℝ)
    (hA : ∀ S, 0 ≤ A S)
    (hrec : ∀ i S, A (insert i S) = A S - B i S)
    (hanti : ∀ i U S, U ⊆ S → B i S ≤ B i U)
    (hneg : ∀ i T, i ∉ T → Disjoint T (N i) → B i T ≤ p i * A T)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hprod : ∀ i, p i ≤ x i * ∏ j ∈ N i, (1 - x j)) :
    ∀ S i, i ∉ S → (1 - x i) * A S ≤ A (insert i S) := by
  refine Finset.strongInduction (p := fun S => ∀ i, i ∉ S →
    (1 - x i) * A S ≤ A (insert i S)) ?_
  intro S ih i hi
  let T := S \ N i
  let D := S ∩ N i
  have hTS : T ⊆ S := Finset.sdiff_subset
  have hDS : D ⊆ S := Finset.inter_subset_left
  have hDN : D ⊆ N i := Finset.inter_subset_right
  have hTN : Disjoint T (N i) :=
    Finset.disjoint_left.mpr (fun _ he hn => (Finset.mem_sdiff.mp he).2 hn)
  have hTD : Disjoint T D :=
    Finset.disjoint_left.mpr (fun _ he hd => (Finset.disjoint_left.mp hTN) he (hDN hd))
  have hu : T ∪ D = S := by
    ext j
    simp only [T, D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hq (j : I) : 0 ≤ 1 - x j := sub_nonneg.mpr (hx1 j).le
  have prior (U : Finset I) (hUS : U ⊆ S) (j : I) (hjS : j ∈ S) (hjU : j ∉ U) :
      (1 - x j) * A U ≤ A (insert j U) := by
    have hlt : U ⊂ S := lt_of_le_of_ne hUS (by
      intro heq
      exact hjU (by simpa only [heq] using hjS))
    exact ih U hlt j hjU
  have hret := extend_avoidance A (fun j => 1 - x j) hq S T hTS prior D hDS hTD
  rw [hu] at hret
  have hprodD : (∏ j ∈ N i, (1 - x j)) ≤ ∏ j ∈ D, (1 - x j) :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hDN (fun j _ => hq j)
      (fun j _ _ => sub_le_self _ (hx0 j))
  have hbad : B i S ≤ x i * A S := by
    calc
      B i S ≤ B i T := hanti i T S hTS
      _ ≤ p i * A T := hneg i T (fun h => hi (hTS h)) hTN
      _ ≤ (x i * ∏ j ∈ D, (1 - x j)) * A T :=
        mul_le_mul_of_nonneg_right
          ((hprod i).trans (mul_le_mul_of_nonneg_left hprodD (hx0 i))) (hA T)
      _ = x i * ((∏ j ∈ D, (1 - x j)) * A T) := mul_assoc _ _ _
      _ ≤ x i * A S := mul_le_mul_of_nonneg_left hret (hx0 i)
  rw [hrec]
  linarith only [hbad]

/-- The asymmetric lopsided local lemma for finite weighted events. The mass
with no conditioning in the hypotheses is the original probability of event i. -/
theorem finite_lopsided_local_lemma {Ω I : Type*} [Fintype Ω] [Fintype I]
    (w : Ω → ℝ) (bad : I → Ω → Prop) (N : I → Finset I) (x : I → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hnorm : ∑ a, w a = 1)
    (hneg : ∀ i S, i ∉ S → Disjoint S (N i) →
      jointAvoidanceMass w bad i S ≤
        jointAvoidanceMass w bad i ∅ * avoidanceMass w bad S)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hprod : ∀ i, jointAvoidanceMass w bad i ∅ ≤ x i * ∏ j ∈ N i, (1 - x j)) :
    (∏ i, (1 - x i)) ≤ avoidanceMass w bad Finset.univ ∧
      0 < avoidanceMass w bad Finset.univ := by
  classical
  let A := avoidanceMass w bad
  let B := jointAvoidanceMass w bad
  have hA (S : Finset I) : 0 ≤ A S := by
    change 0 ≤ avoidanceMass w bad S
    unfold avoidanceMass
    apply Finset.sum_nonneg
    intro a _
    split_ifs
    · exact hw a
    · exact le_rfl
  have hrec (i : I) (S : Finset I) : A (insert i S) = A S - B i S := by
    change avoidanceMass w bad (insert i S) = avoidanceMass w bad S - jointAvoidanceMass w bad i S
    rw [eq_sub_iff_add_eq]
    unfold avoidanceMass jointAvoidanceMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hS : ∀ j ∈ S, ¬ bad j a <;> by_cases hb : bad i a <;>
      simp [Finset.forall_mem_insert, hS, hb]
  have hanti (i : I) (U S : Finset I) (hUS : U ⊆ S) : B i S ≤ B i U := by
    change jointAvoidanceMass w bad i S ≤ jointAvoidanceMass w bad i U
    unfold jointAvoidanceMass
    apply Finset.sum_le_sum
    intro a _
    by_cases hs : bad i a ∧ ∀ j ∈ S, ¬ bad j a
    · have hu : bad i a ∧ ∀ j ∈ U, ¬ bad j a := ⟨hs.1, fun j hj => hs.2 j (hUS hj)⟩
      simp only [if_pos hs, if_pos hu, le_refl]
    · rw [if_neg hs]
      split_ifs
      · exact hw a
      · exact le_rfl
  have step := lopsided_retention A B N (fun i => B i ∅) x hA hrec hanti hneg hx0 hx1 hprod
  have hbound : (∏ i, (1 - x i)) ≤ A Finset.univ := by
    have h := extend_avoidance A (fun i => 1 - x i) (fun i => sub_nonneg.mpr (hx1 i).le)
      Finset.univ ∅ (Finset.empty_subset _) (fun U _ j _ hj => step U j hj)
      Finset.univ (Finset.Subset.refl _) (by simp)
    have hzero : A ∅ = 1 := by simpa [A, avoidanceMass] using hnorm
    simpa only [hzero, mul_one, Finset.empty_union] using h
  exact ⟨hbound, (Finset.prod_pos (fun i _ => sub_pos.mpr (hx1 i))).trans_le hbound⟩

end

end DenseVTSpanning
