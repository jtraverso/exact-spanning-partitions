module

public import SL_ReviewSolutionInterface
public import SL_AnchorData

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

variable {n k h : ℕ}

private abbrev AnchorPos (A : AnchorRequest n k h) :=
  (i : Fin k) × Fin (A.base.order i)

private def lastMarkPos (A : AnchorRequest n k h)
    (three : ∀ a, 3 ≤ A.base.order (A.slot a)) (a : Fin h) : AnchorPos A :=
  ⟨A.slot a, ⟨A.base.order (A.slot a) - 1, by have := three a; omega⟩⟩

/-- Locate a requested physical position in the already routed paths. On a
marked slot its first position comes from the end of the preceding path. -/
private def oldAnchorPos (A : AnchorRequest n k h)
    (three : ∀ a, 3 ≤ A.base.order (A.slot a)) (z : AnchorPos A) : AnchorPos A := by
  classical
  exact if hm : ∃ a, A.slot a = z.1 then
    if z.2.val = 0 then lastMarkPos A three (A.next.symm hm.choose)
    else ⟨z.1, ⟨z.2.val - 1, by omega⟩⟩
  else z

private theorem oldAnchorPos_zero (A : AnchorRequest n k h) (three) (a : Fin h)
    (u : Fin (A.base.order (A.slot a))) (hu : u.val = 0) :
    oldAnchorPos A three ⟨A.slot a, u⟩ = lastMarkPos A three (A.next.symm a) := by
  classical
  have hm : ∃ j, A.slot j = A.slot a := ⟨a,rfl⟩
  have eq : hm.choose = a := A.slot.injective hm.choose_spec
  simp [oldAnchorPos, hm, hu, eq]

private theorem oldAnchorPos_succ (A : AnchorRequest n k h) (three) (a : Fin h)
    (u v : Fin (A.base.order (A.slot a))) (huv : u.val + 1 = v.val) :
    oldAnchorPos A three ⟨A.slot a, v⟩ = ⟨A.slot a, u⟩ := by
  classical
  have hm : ∃ j, A.slot j = A.slot a := ⟨a,rfl⟩
  have hv : v.val ≠ 0 := by omega
  have eq : (⟨v.val - 1, by omega⟩ : Fin (A.base.order (A.slot a))) = u := by
    apply Fin.ext
    simp only
    omega
  simp [oldAnchorPos, hm, hv, eq]

private theorem oldAnchorPos_other (A : AnchorRequest n k h) (three) (i : Fin k)
    (hm : ¬ ∃ a, A.slot a = i) (v : Fin (A.base.order i)) :
    oldAnchorPos A three ⟨i,v⟩ = ⟨i,v⟩ := by
  classical
  simp [oldAnchorPos, hm]

private theorem oldAnchorPos_surjective (A : AnchorRequest n k h) (three) :
    Function.Surjective (oldAnchorPos A three) := by
  rintro ⟨i,u⟩
  by_cases hm : ∃ a, A.slot a = i
  · obtain ⟨a,rfl⟩ := hm
    by_cases hl : u.val + 1 = A.base.order (A.slot a)
    · let first : Fin (A.base.order (A.slot (A.next a))) :=
        ⟨0, by have := three (A.next a); omega⟩
      refine ⟨⟨A.slot (A.next a),first⟩, ?_⟩
      rw [oldAnchorPos_zero A three (A.next a) first rfl, A.next.symm_apply_apply]
      have he : (⟨A.base.order (A.slot a)-1, by have := three a; omega⟩ :
          Fin (A.base.order (A.slot a))) = u := Fin.ext (by simp only; omega)
      simp [lastMarkPos, he]
    · let v : Fin (A.base.order (A.slot a)) := ⟨u.val+1,by omega⟩
      exact ⟨⟨A.slot a,v⟩, oldAnchorPos_succ A three a u v rfl⟩
  · exact ⟨⟨i,u⟩, oldAnchorPos_other A three i hm u⟩

theorem anchorPhysical_of_refined {G J : SimpleGraph (V n)} {F : Finset (V n)}
    (A : AnchorRequest n k h) (b : Fin h → V n) (three : ∀ a, 3 ≤ A.base.order (A.slot a))
    (good : ∀ a, GoodEdge G J F (A.root a) (b a))
    (hw : PhysicalPartition G J F (anchorRefined A b)) : AnchorPhysicalPartition G J F A := by
  classical
  obtain ⟨W, inj, covers, step, ends⟩ := hw
  let value : AnchorPos A → V n := fun z => W z.1 z.2
  let newW (i : Fin k) (u : Fin (A.base.order i)) := value (oldAnchorPos A three ⟨i,u⟩)
  have sur := oldAnchorPos_surjective A three
  have bij : Function.Injective (oldAnchorPos A three) := Finite.injective_iff_surjective.mpr sur
  have marked (a) := ends (A.slot a)
  have tail (a) : value (lastMarkPos A three a) = A.root (A.next a) := by
    have z := marked a
    rw [anchorRefined_mark] at z
    apply z.2.2
    change A.base.order (A.slot a) - 1 + 1 = A.base.order (A.slot a)
    have := three a
    omega
  have head (a) (u : Fin (A.base.order (A.slot a))) (hu : u.val = 0) : W (A.slot a) u = b a := by
    have z := marked a
    rw [anchorRefined_mark] at z
    exact z.2.1 u hu
  have start (a) (u : Fin (A.base.order (A.slot a))) (hu : u.val = 0) :
      newW (A.slot a) u = A.root a := by
    change value (oldAnchorPos A three ⟨A.slot a,u⟩) = _
    rw [oldAnchorPos_zero A three a u hu, tail, A.next.apply_symm_apply]
  have shifted (a) (u v : Fin (A.base.order (A.slot a))) (hu : u.val+1=v.val) :
      newW (A.slot a) v = W (A.slot a) u := by
    change value (oldAnchorPos A three ⟨A.slot a,v⟩) = _
    rw [oldAnchorPos_succ A three a u v hu]
  have same (i) (hm : ¬∃ a, A.slot a=i) (u : Fin (A.base.order i)) : newW i u = W i u := by
    change value (oldAnchorPos A three ⟨i,u⟩) = _
    rw [oldAnchorPos_other A three i hm u]
  refine ⟨newW, inj.comp bij, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,u,he⟩ := (covers x).mp hx
      obtain ⟨⟨j,v⟩,hf⟩ := sur ⟨i,u⟩
      exact ⟨j,v,(congrArg value hf).trans he⟩
    · rintro ⟨i,u,he⟩
      let z := oldAnchorPos A three ⟨i,u⟩
      exact (covers x).mpr ⟨z.1,z.2,he⟩
  · intro i u v huv
    by_cases hm : ∃ a, A.slot a = i
    · obtain ⟨a,rfl⟩ := hm
      rw [shifted a u v huv]
      by_cases hu : u.val=0
      · rw [start a u hu, head a u hu]
        exact good a
      · let j : Fin (A.base.order (A.slot a)) := ⟨u.val-1,by omega⟩
        have hj : j.val+1=u.val := by change u.val-1+1=u.val; omega
        rw [shifted a j u hj]
        exact step _ j u hj
    · rw [same i hm u,same i hm v]
      exact step i u v huv
  · intro i hm
    have z := ends i
    rw [anchorRefined_other A b i hm] at z
    cases he : A.base.ends i with
    | none =>
      rw [he] at z
      exact ⟨z.1, fun u v hu hv => by simpa only [same i hm] using z.2 u v hu hv⟩
    | some xy =>
      rcases xy with ⟨x,y⟩
      rw [he] at z
      exact ⟨z.1,fun u hu => (same i hm u).trans (z.2.1 u hu),
        fun v hv => (same i hm v).trans (z.2.2 v hv)⟩
  · intro a
    refine ⟨three a, start a, ?_⟩
    intro u v hu hv
    let j : Fin (A.base.order (A.slot a)) := ⟨u.val-1,by omega⟩
    have hj : j.val+1=u.val := by
      change u.val-1+1=u.val
      have := three a
      omega
    rw [shifted a j u hj, start (A.next a) v hv]
    have z := marked a
    rw [anchorRefined_mark] at z
    rw [← z.2.2 u hu]
    exact step _ j u hj

end
end DenseVTSpanning
