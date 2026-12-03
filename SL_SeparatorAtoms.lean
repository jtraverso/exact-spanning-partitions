module

public import Mathlib

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

def atomClosed (H : SimpleGraph X) (A : Finset X) : Finset X :=
  Finset.univ.filter (fun y => y ∈ A ∨ ∃ x ∈ A, H.Adj x y)

private theorem mem_ac {H : SimpleGraph X} {A : Finset X} {y : X} :
    y ∈ atomClosed H A ↔ y ∈ A ∨ ∃ x ∈ A, H.Adj x y := by simp [atomClosed]

private theorem ac_ext (H : SimpleGraph X) (A : Finset X) : A ⊆ atomClosed H A :=
  fun _ hx => mem_ac.mpr (Or.inl hx)

private theorem ac_mono (H : SimpleGraph X) {A B : Finset X} (h : A ⊆ B) :
    atomClosed H A ⊆ atomClosed H B := by
  intro y hy
  rcases mem_ac.mp hy with ha | ⟨x,hx,he⟩
  · exact mem_ac.mpr (Or.inl (h ha))
  · exact mem_ac.mpr (Or.inr ⟨x,h hx,he⟩)

private theorem ac_union (H : SimpleGraph X) (A B : Finset X) :
    atomClosed H (A ∪ B) = atomClosed H A ∪ atomClosed H B := by
  ext y
  simp only [mem_ac, Finset.mem_union]
  aesop

private theorem ac_submodular (H : SimpleGraph X) (A B : Finset X) :
    (atomClosed H (A ∩ B)).card + (atomClosed H (A ∪ B)).card ≤
      (atomClosed H A).card + (atomClosed H B).card := by
  have hi : atomClosed H (A ∩ B) ⊆ atomClosed H A ∩ atomClosed H B := by
    intro y hy
    exact Finset.mem_inter.mpr ⟨ac_mono H Finset.inter_subset_left hy,
      ac_mono H Finset.inter_subset_right hy⟩
  rw [ac_union]
  have h := Finset.card_union_add_card_inter (atomClosed H A) (atomClosed H B)
  have := Finset.card_le_card hi
  omega

private theorem ac_exterior (H : SimpleGraph X) (A : Finset X) :
    atomClosed H (atomClosed H A)ᶜ ⊆ Aᶜ := by
  intro y hy
  apply Finset.mem_compl.mpr
  intro ha
  rcases mem_ac.mp hy with ht | ⟨x,hx,he⟩
  · exact (Finset.mem_compl.mp ht) (ac_ext H A ha)
  · exact (Finset.mem_compl.mp hx) (mem_ac.mpr (Or.inr ⟨y,ha,he.symm⟩))

private theorem ac_aut (H : SimpleGraph X) (A : Finset X) (e : H ≃g H) :
    atomClosed H (A.image e) = (atomClosed H A).image e := by
  ext y
  constructor
  · intro hy
    rcases mem_ac.mp hy with h | ⟨z,hz,hadj⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨a,ac_ext H A ha,rfl⟩
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨e.symm y,mem_ac.mpr (Or.inr ⟨a,ha,?_⟩),e.apply_symm_apply y⟩
      exact e.map_rel_iff.mp (by simpa using hadj)
  · intro hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rcases mem_ac.mp hz with ha | ⟨x,hx,hadj⟩
    · exact ac_ext H _ (Finset.mem_image.mpr ⟨z,ha,rfl⟩)
    · exact mem_ac.mpr (Or.inr ⟨e x, Finset.mem_image.mpr ⟨x,hx,rfl⟩,e.map_rel_iff.mpr hadj⟩)

def AtomEligible (H : SimpleGraph X) (A : Finset X) : Prop :=
  A.Nonempty ∧ (atomClosed H A)ᶜ.Nonempty

def atomBoundary (H : SimpleGraph X) (A : Finset X) : ℕ :=
  (atomClosed H A).card - A.card

private theorem atomBoundary_add (H : SimpleGraph X) (A : Finset X) :
    atomBoundary H A + A.card = (atomClosed H A).card := by
  have := Finset.card_le_card (ac_ext H A)
  unfold atomBoundary
  omega

/-- A smallest fragment of minimum vertex boundary is a block of imprimitivity.
Only symmetry of adjacency is needed for its exterior to be another fragment. -/
theorem exists_min_boundary_atom (H : SimpleGraph X) (S : Finset X) (hs : AtomEligible H S) :
    ∃ A : Finset X, AtomEligible H A ∧ atomBoundary H A ≤ atomBoundary H S ∧
      ∀ e : H ≃g H, (A ∩ A.image e).Nonempty → A.image e = A := by
  classical
  let D (k : ℕ) := ∃ A : Finset X, AtomEligible H A ∧ atomBoundary H A = k
  have hex : ∃ k, D k := ⟨_,S,hs,rfl⟩
  let k := Nat.find hex
  have hk : D k := Nat.find_spec hex
  have hmin (A : Finset X) (h : AtomEligible H A) : k ≤ atomBoundary H A :=
    Nat.find_min' hex ⟨A,h,rfl⟩
  let F (a : ℕ) := ∃ A : Finset X, AtomEligible H A ∧ atomBoundary H A = k ∧ A.card = a
  obtain ⟨A0,h0,h0k⟩ := hk
  have he : ∃ a, F a := ⟨_,A0,h0,h0k,rfl⟩
  obtain ⟨A, hA, hAk, hAc⟩ := Nat.find_spec he
  have hsmall (T : Finset X) (ht : AtomEligible H T) (htk : atomBoundary H T = k) :
      A.card ≤ T.card := hAc.trans_le (Nat.find_min' he ⟨T,ht,htk,rfl⟩)
  let E := (atomClosed H A)ᶜ
  have hE : AtomEligible H E := by
    refine ⟨hA.2, ?_⟩
    obtain ⟨x,hx⟩ := hA.1
    exact ⟨x, Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp (ac_exterior H A h)) hx)⟩
  have hext := Finset.card_le_card (ac_exterior H A)
  have hEA : E.card + (atomClosed H A).card = Fintype.card X := by
    simp [E, Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ _)]
  have hAcmp : Aᶜ.card + A.card = Fintype.card X := by
    simp [Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ _)]
  have hEkk : atomBoundary H E = k := by
    change (atomClosed H E).card ≤ Aᶜ.card at hext
    have := atomBoundary_add H E
    have := atomBoundary_add H A
    have := hmin E hE
    omega
  have hAE := hsmall E hE hEkk
  refine ⟨A,hA,hAk.trans_le (hmin S hs),?_⟩
  intro e hi
  let B := A.image e
  let I := A ∩ B
  let U := A ∪ B
  have hB : B.card = A.card := Finset.card_image_of_injective _ e.injective
  have hBC : (atomClosed H B).card = (atomClosed H A).card := by
    rw [show atomClosed H B = _ from ac_aut H A e]
    exact Finset.card_image_of_injective _ e.injective
  have hI : AtomEligible H I := by
    obtain ⟨x,hx⟩ := hA.2
    exact ⟨hi,⟨x,Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp hx)
      (ac_mono H (show I ⊆ A from Finset.inter_subset_left) h))⟩⟩
  have hsub : (atomClosed H I).card + (atomClosed H U).card ≤
      (atomClosed H A).card + (atomClosed H B).card := ac_submodular H A B
  have hbot := hmin I hI
  have hAeq := atomBoundary_add H A
  have hIeq := atomBoundary_add H I
  have hUeq := atomBoundary_add H U
  have hU : AtomEligible H U := by
    refine ⟨hA.1.mono Finset.subset_union_left,?_⟩
    by_contra h
    have hz : (atomClosed H U)ᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hc : (atomClosed H U).card = Fintype.card X := by
      have hn := congrArg Finset.card hz
      simp only [Finset.card_compl, Finset.card_empty] at hn
      have := Finset.card_le_univ (atomClosed H U)
      omega
    have hip : 0 < I.card := Finset.card_pos.mpr hI.1
    omega
  have hUI : U.card + I.card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hUb := hmin U hU
  have hIk : atomBoundary H I = k := by omega
  have hIA := hsmall I hI hIk
  have hlef : I = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hIA
  have hAB : A ⊆ B := by rw [← hlef]; exact Finset.inter_subset_right
  exact (Finset.eq_of_subset_of_card_le hAB hB.le).symm

end
end DenseVTSpanning
