module

public import SL_Hall

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section
variable {C V : Type*} [Fintype C] [DecidableEq V]

/-- For every endpoint that must be shifted, reserve an actual edge into the
opposite side. No reserved neighbour is a terminal or belongs to two shifts. -/
theorem reserve_distinct_shift_neighbors (layer terminals : Finset V)
    (side : V → Bool) (R : V → V → Prop) [DecidableRel R] (y : C → V)
    (hdegree : ∀ i, terminals.card + Fintype.card C ≤
      (layer.filter (fun v => side v ≠ side (y i) ∧ R (y i) v)).card) :
    ∃ z : C → V, Function.Injective z ∧
      ∀ i, z i ∈ layer ∧ z i ∉ terminals ∧ side (z i) ≠ side (y i) ∧ R (y i) (z i) := by
  classical
  let opposite (i : C) := layer.filter (fun v => side v ≠ side (y i) ∧ R (y i) v)
  let near (i : C) := opposite i \ terminals
  have hnear (i : C) : Fintype.card C ≤ (near i).card := by
    have hsub : opposite i ⊆ near i ∪ terminals := by
      intro v hv
      by_cases ht : v ∈ terminals
      · exact Finset.mem_union_right _ ht
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,ht⟩)
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hh : terminals.card + Fintype.card C ≤ (opposite i).card := hdegree i
    omega
  have hall (S : Finset C) : S.card ≤ (S.biUnion near).card := by
    by_cases h : S.Nonempty
    · obtain ⟨i,hi⟩ := h
      have hsub : near i ⊆ S.biUnion near := by
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨i,hi,hv⟩
      exact (Finset.card_le_univ S).trans ((hnear i).trans (Finset.card_le_card hsub))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨z,hinj,hz⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  refine ⟨z,hinj,fun i => ?_⟩
  obtain ⟨hop,hterm⟩ := Finset.mem_sdiff.mp (hz i)
  obtain ⟨hl,hs,he⟩ := Finset.mem_filter.mp hop
  exact ⟨hl,hterm,hs,he⟩

/-- Deleting precisely one chosen endpoint from each same-side demand
restores the side balance and leaves the disjoint free sample intact. -/
theorem balance_after_terminal_shifts (layer sample : Finset V) (side : V → Bool)
    (y : C → V) (hy : Function.Injective y) (hyL : ∀ i, y i ∈ layer)
    (hs : sample ⊆ layer) (hanchor : ∀ i, y i ∉ sample)
    (hbal : (layer.filter (fun v => side v = true)).card +
        (Finset.univ.filter (fun i => side (y i) = false)).card =
      (layer.filter (fun v => side v = false)).card +
        (Finset.univ.filter (fun i => side (y i) = true)).card) :
    let remaining := layer \ Finset.univ.image y
    (remaining.filter (fun v => side v = true)).card =
      (remaining.filter (fun v => side v = false)).card ∧ sample ⊆ remaining := by
  classical
  let removed := Finset.univ.image y
  let L (b : Bool) := layer.filter (fun v => side v = b)
  let D (b : Bool) := Finset.univ.filter (fun i => side (y i) = b)
  have counts (b : Bool) :
      ((layer \ removed).filter (fun v => side v = b)).card + (D b).card = (L b).card := by
    have hsub : (D b).image y ⊆ L b := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨hyL i,(Finset.mem_filter.mp hi).2⟩
    have he : (layer \ removed).filter (fun v => side v = b) = L b \ (D b).image y := by
      ext v
      constructor
      · intro hv
        obtain ⟨hl,hsb⟩ := Finset.mem_filter.mp hv
        obtain ⟨hlv,hnot⟩ := Finset.mem_sdiff.mp hl
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hlv,hsb⟩,?_⟩
        rintro hv
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact hnot (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      · intro hv
        obtain ⟨hlv,hnot⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨hl,hsb⟩ := Finset.mem_filter.mp hlv
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hl,?_⟩,hsb⟩
        intro hrem
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hrem
        exact hnot (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsb⟩,rfl⟩)
    rw [he,← Finset.card_image_of_injective (D b) hy]
    exact Finset.card_sdiff_add_card_eq_card hsub
  change (L true).card + (D false).card = (L false).card + (D true).card at hbal
  constructor
  · have hp := counts true
    have hm := counts false
    change ((layer \ removed).filter _).card = ((layer \ removed).filter _).card
    omega
  · intro v hv
    refine Finset.mem_sdiff.mpr ⟨hs hv,?_⟩
    intro hrem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hrem
    exact hanchor i hv

end
end DenseVTSpanning
