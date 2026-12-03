module

public import SL_MatchedFreePool

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- With a protected matching, distinct protected ends from opposite sides
cannot hit the same index. Its exact surviving size depends only on the
projections and the forbidden vertices, independently of the chosen matching. -/
theorem freePairPool_protected_count {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (e f : I ↪ V) (D : Finset V) (havoid : ∀ i, ¬ (e i ∈ D ∧ f i ∈ D)) :
    (freePairPool e f D).card + ((Finset.univ.map e) ∩ D).card + ((Finset.univ.map f) ∩ D).card =
      Fintype.card I := by
  let S := freePairPool e f D
  let hit (a : I ↪ V) := Finset.univ.filter (fun i => a i ∈ D)
  have hhit (a : I ↪ V) : (hit a).card = ((Finset.univ.map a) ∩ D).card := by
    have h : (hit a).map a = (Finset.univ.map a) ∩ D := by
      ext u
      constructor
      · intro hu
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
        exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,
          (Finset.mem_filter.mp hi).2⟩
      · intro hu
        obtain ⟨hi,hD⟩ := Finset.mem_inter.mp hu
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD⟩,rfl⟩
    rw [← h,Finset.card_map]
  have hd : Disjoint (hit e) (hit f) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact havoid i ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2⟩
  have hc : Finset.univ \ S = hit e ∪ hit f := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, freePairPool_endpoints,
      hit, Finset.mem_union, Finset.mem_filter]
    tauto
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [hc, Finset.card_union_of_disjoint hd, Finset.card_univ] at h
  rw [← hhit e,← hhit f]
  change S.card+(hit e).card+(hit f).card = Fintype.card I
  omega

end
end DenseVTSpanning
