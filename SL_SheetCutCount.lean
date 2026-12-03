module

public import SL_CutRectangle

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Splitting a cover cut by its sheets counts each crossing edge exactly
once. The source orders the edge by its cut side and the target by its sheet. -/
theorem sheet_cut_count {X : Type*} [DecidableEq X]
    (R : X → X → Prop) [DecidableRel R] (side : X → Bool)
    (hsym : ∀ {u v}, R u v → R v u) (hopp : ∀ {u v}, R u v → side u ≠ side v)
    (A B L T : Finset X) (hA : ∀ u ∈ A, side u = false)
    (hB : ∀ u ∈ B, side u = true) (hL : L ⊆ A) (hT : T ⊆ B) :
    (( (L ∪ T).product ((A \ L) ∪ (B \ T))).filter (fun e => R e.1 e.2)).card =
      bipartiteBoundary R A B L T := by
  classical
  let left (e : X × X) : X × X := if side e.1 = false then e else e.swap
  let front (e : X × X) : X × X := if e.1 ∈ L then e else e.swap
  let E := ((L ∪ T).product ((A \ L) ∪ (B \ T))).filter (fun e => R e.1 e.2)
  let F := (A.product B).filter (fun e => R e.1 e.2 ∧
    ((e.1 ∈ L ∧ e.2 ∉ T) ∨ (e.1 ∉ L ∧ e.2 ∈ T)))
  have fromE (e : X × X) (he : e ∈ E) : left e ∈ F ∧ front (left e) = e := by
    rcases e with ⟨u,v⟩
    obtain ⟨hp,hr⟩ := Finset.mem_filter.mp he
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp hp
    have hn := hopp hr
    rcases Finset.mem_union.mp hu with hl | ht
    · have su := hA u (hL hl)
      rcases Finset.mem_union.mp hv with h | h
      · exact False.elim (hn (su.trans (hA v (Finset.mem_sdiff.mp h).1).symm))
      · obtain ⟨hb,hnot⟩ := Finset.mem_sdiff.mp h
        simp only [left, su, if_true]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL hl,hb⟩,hr,Or.inl ⟨hl,hnot⟩⟩,
          by simp [front,hl]⟩
    · have su := hB u (hT ht)
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨ha,hnot⟩ := Finset.mem_sdiff.mp h
        simp only [left, su, Bool.true_eq_false, if_false, Prod.swap]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hT ht⟩,hsym hr,Or.inr ⟨hnot,ht⟩⟩,
          by simp [front,hnot]⟩
      · exact False.elim (hn (su.trans (hB v (Finset.mem_sdiff.mp h).1).symm))
  have fromF (e : X × X) (he : e ∈ F) : front e ∈ E ∧ left (front e) = e := by
    rcases e with ⟨u,v⟩
    obtain ⟨hp,hr,hcases⟩ := Finset.mem_filter.mp he
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    rcases hcases with ⟨hl,hnot⟩ | ⟨hnot,ht⟩
    · simp only [front,hl,if_true]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_union_left _ hl,
        Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb,hnot⟩)⟩,hr⟩, by simp [left,hA u ha]⟩
    · simp only [front,hnot,if_false,Prod.swap]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_union_right _ ht,
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hnot⟩)⟩,hsym hr⟩, by simp [left,hB v hb]⟩
  change E.card = F.card
  exact Finset.card_bij (fun e _ => left e) (fun e he => (fromE e he).1)
    (fun e he f hf h => (fromE e he).2.symm.trans ((congrArg front h).trans (fromE f hf).2))
    (fun e he => ⟨front e,(fromF e he).1,(fromF e he).2⟩)

end
end DenseVTSpanning
