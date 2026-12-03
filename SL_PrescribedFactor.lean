module

public import SL_RectangleMatching

@[expose] public section

namespace DenseVTSpanning

open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A prescribed bijection between protected tails and heads extends to a
spanning successor permutation. Only the unprescribed arcs must be physical.
The protected set costs one unit of semidegree and rectangle gain per vertex. -/
theorem rectangle_factor_extending (R : V → V → Prop) [DecidableRel R]
    (D T : Finset V) (f : D ≃ T) (g b τ : ℝ)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hgain : (D.card : ℝ) ≤ g * Fintype.card V)
    (hmass : 0 < b * (Fintype.card V : ℝ)^2)
    (hout : ∀ u ∉ D, τ * (Fintype.card V : ℝ) + D.card ≤ (Finset.univ.filter (R u)).card)
    (hin : ∀ v ∉ T, τ * (Fintype.card V : ℝ) + D.card ≤
      (Finset.univ.filter (fun u => R u v)).card) :
    ∃ p : Equiv.Perm V, (∀ u : D, p u.val = (f u).val) ∧
      ∀ u ∉ D, R u (p u) := by
  classical
  let A := (Finset.univ : Finset V) \ D
  let B := (Finset.univ : Finset V) \ T
  have hdt : D.card = T.card := by simpa using Fintype.card_congr f
  have hsizeA : A.card + D.card = Fintype.card V := by
    simpa only [A, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  have hsizeB : B.card + T.card = Fintype.card V := by
    simpa only [B, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have ha (u : V) : u ∈ A ↔ u ∉ D := by simp [A]
  have hb (v : V) : v ∈ B ↔ v ∉ T := by simp [B]
  let near (u : A) := B.filter (R u.val)
  have hall (W : Finset A) : W.card ≤ (W.biUnion near).card := by
    by_contra! hdef
    let X := W.image Subtype.val
    let N := W.biUnion near
    let Y := B \ N
    have hXA : X ⊆ A := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact u.property
    have hNB : N ⊆ B := by
      intro v hv
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp hu).1
    have hxc : X.card = W.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hnc : N.card < X.card := by simpa only [hxc] using hdef
    have hyc : Y.card + N.card = B.card := Finset.card_sdiff_add_card_eq_card hNB
    have hxu : X.card ≤ A.card := Finset.card_le_card hXA
    have hcu : ((Finset.univ : Finset V) \ X).card + X.card = Fintype.card V := by
      simpa only [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
    have blocked {u v : V} (hu : u ∈ X) (hv : v ∈ Y) : ¬ R u v := by
      intro he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
      apply (Finset.mem_sdiff.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1,he⟩⟩
    have hrow : Finset.univ.filter (R x) ⊆ N ∪ T := by
      intro v hv
      by_cases hT : v ∈ T
      · exact Finset.mem_union_right _ hT
      · by_contra hbad
        have hN : v ∉ N := fun h => hbad (Finset.mem_union_left T h)
        exact blocked hx (Finset.mem_sdiff.mpr ⟨(hb v).2 hT,hN⟩) (Finset.mem_filter.mp hv).2
    have hcol : Finset.univ.filter (fun u => R u y) ⊆ Finset.univ \ X := by
      intro u hu
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => blocked h hy (Finset.mem_filter.mp hu).2⟩
    have hrow' : ((Finset.univ.filter (R x)).card : ℝ) ≤ N.card + (T.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hrow).trans (Finset.card_union_le _ _)
    have hcol' : ((Finset.univ.filter (fun u => R u y)).card : ℝ) ≤
        ((Finset.univ : Finset V) \ X).card := by exact_mod_cast Finset.card_le_card hcol
    have hcu' : (((Finset.univ : Finset V) \ X).card : ℝ) + X.card = Fintype.card V := by
      exact_mod_cast hcu
    have hnc' : (N.card : ℝ) < X.card := by exact_mod_cast hnc
    have hsmall := hout x ((ha x).mp (hXA hx))
    have hlarge := hin y ((hb y).mp (Finset.mem_sdiff.mp hy).1)
    rw [← hdt] at hrow'
    have middle : τ * (Fintype.card V : ℝ) ≤ X.card ∧
        (X.card : ℝ) ≤ (1-τ) * Fintype.card V := by
      constructor
      · linarith only [hsmall,hrow',hnc']
      · linarith only [hlarge,hcol',hcu',Nat.cast_nonneg (α := ℝ) D.card]
    have hsumNat : Fintype.card V ≤ X.card + Y.card + D.card := by omega
    have hsum : (Fintype.card V : ℝ) ≤ X.card + (Y.card : ℝ) + D.card := by exact_mod_cast hsumNat
    have nearSize : (1-g) * (Fintype.card V : ℝ) ≤ X.card + (Y.card : ℝ) := by
      linarith only [hsum,hgain]
    have hpositive := hrect.2 X (Finset.subset_univ _) Y (Finset.subset_univ _)
      (Or.inl (by simpa only [Finset.card_univ] using middle))
      (by simpa only [Finset.card_univ] using nearSize)
    have hempty : rectangleEdges R X Y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hmem, hedge⟩ := Finset.mem_filter.mp he
      exact blocked (Finset.mem_product.mp hmem).1 (Finset.mem_product.mp hmem).2 hedge
    rw [hempty,Finset.card_empty, Nat.cast_zero, Finset.card_univ] at hpositive
    exact (not_lt_of_ge hpositive) hmass
  obtain ⟨m, hm, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  have hmB (x : A) : m x ∈ B := (Finset.mem_filter.mp (hmem x)).1
  have hmR (x : A) : R x.val (m x) := (Finset.mem_filter.mp (hmem x)).2
  let next (u : V) := if hu : u ∈ D then (f ⟨u,hu⟩).val else m ⟨u,(ha u).2 hu⟩
  have nextD (x : D) : next x.val = (f x).val := by simp [next,x.property]
  have nextA (x : A) : next x.val = m x := by simp [next,(ha x.val).mp x.property]
  have inj : Function.Injective next := by
    intro x y h
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · have he : (f ⟨x,hx⟩).val = (f ⟨y,hy⟩).val := (nextD ⟨x,hx⟩).symm.trans (h.trans (nextD ⟨y,hy⟩))
        exact congrArg Subtype.val (f.injective (Subtype.ext he))
      · let z : A := ⟨y,(ha y).2 hy⟩
        have he : (f ⟨x,hx⟩).val = m z := (nextD ⟨x,hx⟩).symm.trans (h.trans (nextA z))
        exact ((hb _).mp (hmB z) (he ▸ (f ⟨x,hx⟩).property)).elim
    · let z : A := ⟨x,(ha x).2 hx⟩
      by_cases hy : y ∈ D
      · have he : (f ⟨y,hy⟩).val = m z := (nextD ⟨y,hy⟩).symm.trans (h.symm.trans (nextA z))
        exact ((hb _).mp (hmB z) (he ▸ (f ⟨y,hy⟩).property)).elim
      · let w : A := ⟨y,(ha y).2 hy⟩
        exact congrArg Subtype.val (hm ((nextA z).symm.trans (h.trans (nextA w))))
  let p := Equiv.ofBijective next ((Fintype.bijective_iff_injective_and_card next).2 ⟨inj,rfl⟩)
  refine ⟨p,nextD,?_⟩
  intro x hx
  let z : A := ⟨x,(ha x).2 hx⟩
  change R x (next z.val)
  rw [nextA z]
  exact hmR z

/-- A rectangular digraph with the two semidegree bounds has a spanning
cycle factor, represented by a permutation of all vertices. -/
theorem rectangle_spanning_cycle_factor (R : V → V → Prop) [DecidableRel R]
    (g b τ : ℝ) (hg : 0 ≤ g)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hmass : 0 < b * (Fintype.card V : ℝ)^2)
    (hout : ∀ u, τ * (Fintype.card V : ℝ) ≤ (Finset.univ.filter (R u)).card)
    (hin : ∀ v, τ * (Fintype.card V : ℝ) ≤ (Finset.univ.filter (fun u => R u v)).card) :
    ∃ p : Equiv.Perm V, ∀ u, R u (p u) := by
  classical
  obtain ⟨p,_,hp⟩ := rectangle_factor_extending R ∅ ∅ (Equiv.refl _) g b τ hrect
    (by simpa using mul_nonneg hg (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)) hmass
    (fun u _ => by simpa using hout u) (fun v _ => by simpa using hin v)
  exact ⟨p,fun u => hp u (Finset.notMem_empty _)⟩

end

end DenseVTSpanning
