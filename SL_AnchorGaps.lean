module

public import SL_AnchorAssembly

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Read all marked gaps from a physical partition as simultaneous directed
vertex sequences of exactly the stipulated edge lengths. Their half-open
arcs (including the starting marks and excluding the ending marks) are
globally vertex-disjoint and simple. In particular a single fixed mark
is allowed to be both endpoints of its closed arc. -/
theorem anchorPhysical_exact_gaps {n k h : ℕ} {G J : SimpleGraph (V n)}
    {F : Finset (V n)} {A : AnchorRequest n k h}
    (cover : AnchorPhysicalPartition G J F A) :
    ∃ arc : (a : Fin h) → Fin (A.base.order (A.slot a) + 1) → V n,
      (∀ a u, u.val = 0 → arc a u = A.root a) ∧
      (∀ a u, u.val = A.base.order (A.slot a) → arc a u = A.root (A.next a)) ∧
      (∀ a u v, u.val + 1 = v.val → GoodEdge G J F (arc a u) (arc a v)) ∧
      Function.Injective (fun z : (a : Fin h) × Fin (A.base.order (A.slot a)) =>
        arc z.1 z.2.castSucc) := by
  classical
  obtain ⟨W, inj, _, step, _, marked⟩ := cover
  let arc (a : Fin h) (u : Fin (A.base.order (A.slot a) + 1)) : V n :=
    if hu : u.val < A.base.order (A.slot a) then W (A.slot a) ⟨u.val,hu⟩
    else A.root (A.next a)
  have interior (a) (u : Fin (A.base.order (A.slot a))) :
      arc a u.castSucc = W (A.slot a) u := by
    simp [arc,u.isLt]
  refine ⟨arc, ?_, ?_, ?_, ?_⟩
  · intro a u hu
    have big := (marked a).1
    have inside : u.val < A.base.order (A.slot a) := by omega
    simp only [arc, dif_pos inside]
    exact (marked a).2.1 _ hu
  · intro a u hu
    simp [arc,hu]
  · intro a u v adj
    have hi : u.val < A.base.order (A.slot a) := by omega
    simp only [arc, dif_pos hi]
    by_cases hj : v.val < A.base.order (A.slot a)
    · simp only [dif_pos hj]
      exact step (A.slot a) _ _ adj
    · simp only [dif_neg hj]
      have last : u.val + 1 = A.base.order (A.slot a) := by omega
      let first : Fin (A.base.order (A.slot (A.next a))) :=
        ⟨0,by have := (marked (A.next a)).1; omega⟩
      have e := (marked a).2.2 (⟨u.val,hi⟩) first last rfl
      rwa [(marked (A.next a)).2.1 first rfl] at e
  · rintro ⟨a,u⟩ ⟨b,v⟩ equal
    change arc a u.castSucc = arc b v.castSucc at equal
    rw [interior, interior] at equal
    have e : (⟨A.slot a,u⟩ : (i : Fin k) × Fin (A.base.order i)) = ⟨A.slot b,v⟩ :=
      inj equal
    have eab : a = b := A.slot.injective (congrArg Sigma.fst e)
    have euv : u.val = v.val :=
      congrArg (fun z : (i : Fin k) × Fin (A.base.order i) => z.2.val) e
    subst b
    exact congrArg (Sigma.mk a) (Fin.ext euv)

end
end DenseVTSpanning
