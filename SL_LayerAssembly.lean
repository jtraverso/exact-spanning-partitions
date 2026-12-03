module

public import SL_F03Statements

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators Classical

noncomputable section

/-- Local simple routes inside disjoint surviving layers assemble into the frozen
physical witness. Their lengths and the global order identity imply that every
survivor is covered; no individual layer-surjectivity assumption is required. -/
theorem physicalPartition_of_disjoint_layers {n k : ℕ}
    (G J : SimpleGraph (V n)) (F : Finset (V n)) (R : Request n k)
    (hsize : (∑ i, R.order i) + F.card = n)
    (layer : Fin k → Finset (V n))
    (hdis : ∀ i j, i ≠ j → Disjoint (layer i) (layer j))
    (hclean : ∀ i, Disjoint (layer i) F)
    (path : ∀ i, Fin (R.order i) ↪ (layer i))
    (hstep : ∀ i (u v : Fin (R.order i)), u.val + 1 = v.val →
      GoodEdge G J F (path i u).val (path i v).val)
    (hend : ∀ i, match R.ends i with
      | none => 3 ≤ R.order i ∧ ∀ (u v : Fin (R.order i)),
          u.val + 1 = R.order i → v.val = 0 → GoodEdge G J F (path i u).val (path i v).val
      | some (a,b) => 2 ≤ R.order i ∧
          (∀ (u : Fin (R.order i)), u.val = 0 → (path i u).val = a) ∧
          (∀ (v : Fin (R.order i)), v.val + 1 = R.order i → (path i v).val = b)) :
    PhysicalPartition G J F R := by
  classical
  let W (i : Fin k) (u : Fin (R.order i)) := (path i u).val
  let Idx := Sigma (fun i => Fin (R.order i))
  let vertex (z : Idx) := W z.1 z.2
  have outside (i) (u : Fin (R.order i)) : W i u ∉ F :=
    Finset.disjoint_left.mp (hclean i) (path i u).property
  have hinj : Function.Injective vertex := by
    rintro ⟨i,u⟩ ⟨j,v⟩ heq
    change W i u = W j v at heq
    have hij : i = j := by
      by_contra hne
      have hv : W j v ∈ layer j := (path j v).property
      rw [← heq] at hv
      exact Finset.disjoint_left.mp (hdis i j hne) (path i u).property hv
    subst j
    have huv := (path i).injective (Subtype.ext heq)
    subst v
    rfl
  let survivors := (Finset.univ : Finset (V n)) \ F
  let useVertex (z : Idx) : survivors :=
    ⟨vertex z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside z.1 z.2⟩⟩
  have huse : Function.Injective useVertex := fun _ _ h => hinj (congrArg Subtype.val h)
  have hsurvNat : survivors.card + F.card = n := by
    simpa [survivors] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
  have hcount : Fintype.card Idx = ∑ i, R.order i := by simp [Idx]
  have hcard : Fintype.card Idx = Fintype.card survivors := by
    rw [Fintype.card_coe]
    omega
  have honto := ((Fintype.bijective_iff_injective_and_card useVertex).2 ⟨huse,hcard⟩).2
  refine ⟨W, hinj, ?_, hstep, hend⟩
  intro v
  constructor
  · intro hv
    let y : survivors := ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
    obtain ⟨z, hz⟩ := honto y
    exact ⟨z.1, z.2, congrArg Subtype.val hz⟩
  · rintro ⟨i,j,rfl⟩
    exact outside i j

end

end DenseVTSpanning
