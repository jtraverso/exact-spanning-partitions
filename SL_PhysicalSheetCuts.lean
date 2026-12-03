module

public import SL_SheetCutCount
public import SL_StrongPartition

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

def blockSheet {n : ℕ} (P : Partition n) (x : V n × Bool) (b : Bool) : Finset (V n × Bool) :=
  (Finset.univ.filter (SameLift P x)).filter (fun z => z.2 = b)

@[simp] private theorem in_sheet {n : ℕ} {P : Partition n} {x z : V n × Bool} {b : Bool} :
    z ∈ blockSheet P x b ↔ SameLift P x z ∧ z.2 = b := by simp [blockSheet]

theorem block_sheet_boundary {n d k : ℕ} {P : Partition n} {G : SimpleGraph (V n)}
    (hcut : StrongCoverCuts G P d) (hkd : k ≤ d) (x : V n × Bool)
    (L : Finset (V n × Bool)) (hL : L ⊆ blockSheet P x false)
    (T : Finset (V n × Bool)) (hT : T ⊆ blockSheet P x true) :
    let A := blockSheet P x false
    let B := blockSheet P x true
    ((d:ℝ)/80) * ((min k (min (L.card + T.card) ((A \ L).card + (B \ T).card)) : ℕ) : ℝ) ≤
      (bipartiteBoundary (LiftAdj G) A B L T : ℝ) := by
  classical
  let A := blockSheet P x false
  let B := blockSheet P x true
  let F := Finset.univ.filter (SameLift P x)
  change _ ≤ (bipartiteBoundary (LiftAdj G) A B L T : ℝ)
  have splitF : F = A ∪ B := by
    ext z
    simp only [F,A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,in_sheet]
    cases z.2 <;> simp
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    have h := (in_sheet.mp ha).2.symm.trans (in_sheet.mp hb).2
    contradiction
  have disLT := dis.mono hL hT
  have disRest : Disjoint (A \ L) (B \ T) := dis.mono Finset.sdiff_subset Finset.sdiff_subset
  have hdiff : F \ (L ∪ T) = (A \ L) ∪ (B \ T) := by
    rw [splitF]
    ext z
    have e₁ : z ∈ L → z ∈ A := fun h => hL h
    have e₂ : z ∈ T → z ∈ B := fun h => hT h
    have e₃ : z ∈ A → z ∈ B → False := fun ha hb => Finset.disjoint_left.mp dis ha hb
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hs : L ∪ T ⊆ F := splitF.symm ▸ Finset.union_subset_union hL hT
  have hc := hcut x (L ∪ T) hs
  change min ((d:ℝ)*((min (L ∪ T).card (F \ (L ∪ T)).card : ℕ) : ℝ)/4) ((d:ℝ)^2/80) ≤ _ at hc
  have he := sheet_cut_count (LiftAdj G) Prod.snd (fun h => ⟨h.1.symm,h.2.symm⟩)
    (fun h => h.1) A B L T (fun z h => (in_sheet.mp h).2) (fun z h => (in_sheet.mp h).2) hL hT
  change _ ≤ ((((L ∪ T).product (F \ (L ∪ T))).filter (fun e => LiftAdj G e.1 e.2)).card : ℝ) at hc
  rw [hdiff, he, Finset.card_union_of_disjoint disLT, Finset.card_union_of_disjoint disRest] at hc
  let m := min (L.card + T.card) ((A \ L).card + (B \ T).card)
  have hm : ((min k m : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
  have hd : ((min k m : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr ((min_le_left _ _).trans hkd)
  refine le_trans (le_min ?_ ?_) hc
  · have hmul := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d : (0:ℝ) ≤ d)
    change (d:ℝ)/80 * (min k m : ℕ) ≤ (d:ℝ)*m/4
    nlinarith only [hmul, mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  · change (d:ℝ)/80 * (min k m : ℕ) ≤ (d:ℝ)^2/80
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

end
end DenseVTSpanning
