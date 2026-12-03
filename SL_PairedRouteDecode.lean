module

public import SL_F03Statements

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section
variable {I W : Type*} {t : ℕ}

/-- The index at physical position j is the pair numbered floor(j/2). -/
def pairRouteIndex (j : Fin (2*t)) : Fin t :=
  ⟨j.val/2,by have := j.isLt; omega⟩

/-- List the left and right endpoints of each matching index consecutively. -/
def decodedPairRoute (e f : I ↪ W) (route : Fin t → I) (j : Fin (2*t)) : W :=
  if j.val%2=0 then e (route (pairRouteIndex j)) else f (route (pairRouteIndex j))

theorem decodedPairRoute_positions (e f : I ↪ W) (route : Fin t → I) (i : Fin t) :
    decodedPairRoute e f route ⟨2*i.val,by have := i.isLt; omega⟩ = e (route i) ∧
    decodedPairRoute e f route ⟨2*i.val+1,by have := i.isLt; omega⟩ = f (route i) := by
  have h₁ : pairRouteIndex (t:=t) ⟨2*i.val,by have := i.isLt; omega⟩ = i := by
    apply Fin.ext
    change (2*i.val)/2 = i.val
    omega
  have h₂ : pairRouteIndex (t:=t) ⟨2*i.val+1,by have := i.isLt; omega⟩ = i := by
    apply Fin.ext
    change (2*i.val+1)/2 = i.val
    omega
  simp only [decodedPairRoute,show (2*i.val)%2=0 by omega,
    show ¬ (2*i.val+1)%2=0 by omega,ite_true,ite_false,h₁,h₂,and_self]

/-- The decoder uses exactly the two matched endpoints of each used index. -/
theorem decodedPairRoute_uses (e f : I ↪ W) (route : Fin t → I) (w : W) :
    (∃ j, decodedPairRoute e f route j = w) ↔ ∃ i, e (route i)=w ∨ f (route i)=w := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨pairRouteIndex j,?_⟩
    unfold decodedPairRoute at hj
    split at hj
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro ⟨i,h|h⟩
    · exact ⟨_,(decodedPairRoute_positions e f route i).1.trans h⟩
    · exact ⟨_,(decodedPairRoute_positions e f route i).2.trans h⟩

/-- A simple path on matching indices decodes injectively on disjoint
physical sides. The hypothesis only involves the indices on this path. -/
theorem decodedPairRoute_injective (e f : I ↪ W) (route : Fin t ↪ I)
    (hsep : ∀ i j, e (route i) ≠ f (route j)) : Function.Injective (decodedPairRoute e f route) := by
  intro i j h
  unfold decodedPairRoute at h
  by_cases hi : i.val%2=0 <;> by_cases hj : j.val%2=0 <;> simp only [hi,hj,ite_true,ite_false] at h
  · have h' := congrArg Fin.val (route.injective (e.injective h))
    change i.val/2 = j.val/2 at h'
    exact Fin.ext (by omega)
  · exact (hsep _ _ h).elim
  · exact (hsep _ _ h.symm).elim
  · have h' := congrArg Fin.val (route.injective (f.injective h))
    change i.val/2 = j.val/2 at h'
    exact Fin.ext (by omega)

theorem decodedPairRoute_steps (e f : I ↪ W) (route : Fin t → I) (R : W → W → Prop)
    (hmate : ∀ i, R (e (route i)) (f (route i)))
    (hnext : ∀ i j : Fin t, i.val+1=j.val → R (f (route i)) (e (route j)))
    (u v : Fin (2*t)) (h : u.val+1=v.val) :
    R (decodedPairRoute e f route u) (decodedPairRoute e f route v) := by
  by_cases hu : u.val%2=0
  · have hv : ¬ v.val%2=0 := by omega
    have hi : pairRouteIndex u = pairRouteIndex v := by
      apply Fin.ext
      change u.val/2 = v.val/2
      omega
    simpa only [decodedPairRoute,hu,hv,ite_false,ite_true,hi] using hmate (pairRouteIndex v)
  · have hv : v.val%2=0 := by omega
    have hh : (pairRouteIndex u).val+1 = (pairRouteIndex v).val := by
      change u.val/2+1 = v.val/2
      omega
    simpa only [decodedPairRoute,hu,hv,ite_false,ite_true] using hnext _ _ hh

theorem decodedPairRoute_ends (e f : I ↪ W) (route : Fin t → I) (ht : 0 < t) :
    (∀ u : Fin (2*t), u.val=0 → decodedPairRoute e f route u = e (route ⟨0,ht⟩)) ∧
    (∀ v : Fin (2*t), v.val+1=2*t → decodedPairRoute e f route v =
      f (route ⟨t-1,by omega⟩)) := by
  constructor
  · intro u hu
    have hx : pairRouteIndex u = ⟨0,ht⟩ := by apply Fin.ext; change u.val/2=0; omega
    simp only [decodedPairRoute,show u.val%2=0 by omega,ite_true,hx]
  · intro v hv
    have hx : pairRouteIndex v = ⟨t-1,by omega⟩ := by apply Fin.ext; change v.val/2=t-1; omega
    simp only [decodedPairRoute,show ¬ v.val%2=0 by omega,ite_false,hx]

/-- The cycle-closing arc becomes the edge from the final physical right
endpoint to the initial left endpoint. -/
theorem decodedPairRoute_close (e f : I ↪ W) (route : Fin t → I) (ht : 0 < t)
    (R : W → W → Prop) (hclose : R (f (route ⟨t-1,by omega⟩)) (e (route ⟨0,ht⟩)))
    (u v : Fin (2*t)) (hu : u.val+1=2*t) (hv : v.val=0) :
    R (decodedPairRoute e f route u) (decodedPairRoute e f route v) := by
  rw [(decodedPairRoute_ends e f route ht).2 u hu,(decodedPairRoute_ends e f route ht).1 v hv]
  exact hclose

end
end DenseVTSpanning
