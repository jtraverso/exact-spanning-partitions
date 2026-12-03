module

public import SL_SeparatorAtoms
public import SL_OrbitBoundary

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

private def exitNbrs (H : SimpleGraph X) (A : Finset X) (x : X) :=
  (Finset.univ.filter (fun y => y ∉ A ∧ H.Adj x y))

private theorem exit_aut (H : SimpleGraph X) (A : Finset X) (x : X) (e : H ≃g H) :
    (exitNbrs H (A.image e) (e x)).card = (exitNbrs H A x).card := by
  have hmem (y : X) : e y ∈ A.image e ↔ y ∈ A := by
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp h
      rwa [← e.injective he]
    · intro h
      exact Finset.mem_image.mpr ⟨y,h,rfl⟩
  symm
  apply Finset.card_bij (fun y _ => e y)
  · intro y hy
    obtain ⟨hA,hxy⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hA ((hmem _).mp h),e.map_rel_iff.mpr hxy⟩
  · intro a _ b _ h
    exact e.injective h
  · intro b hb
    obtain ⟨hne,hed⟩ := (Finset.mem_filter.mp hb).2
    refine ⟨e.symm b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩, e.apply_symm_apply _⟩
    · intro h
      exact hne (by simpa using (hmem _).mpr h)
    · exact e.map_rel_iff.mp (by simpa using hed)

private theorem edge_leaves (H : SimpleGraph X) (hc : H.Connected)
    {A : Finset X} (hA : A.Nonempty) (hOut : Aᶜ.Nonempty) :
    ∃ a ∈ A, ∃ b ∉ A, H.Adj a b := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hOut
  by_contra h
  have keep {x y : X} (w : H.Walk x y) : x ∈ A → y ∈ A := by
    induction w with
    | nil => exact id
    | cons he _ ih =>
      intro hx
      apply ih
      by_contra hbad
      exact h ⟨_,hx,_,hbad,he⟩
  obtain ⟨w⟩ := hc.preconnected a b
  exact (Finset.mem_compl.mp hb) (keep w ha)

/-- A proper block whose translates are disjoint or equal has at least as
many outside neighbours as vertices in the block. Count the outgoing edges
using the fact that all vertices have the same degree outside their own block. -/
theorem block_card_le_vertex_boundary (H : SimpleGraph X) (hc : H.Connected)
    (ht : ∀ x y, ∃ e : H ≃g H, e x = y) (A : Finset X) (ha : AtomEligible H A)
    (hb : ∀ e : H ≃g H, (A ∩ A.image e).Nonempty → A.image e = A) :
    A.card ≤ atomBoundary H A := by
  classical
  have aclosed : A ⊆ atomClosed H A := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hx⟩
  obtain ⟨z,hz⟩ := ha.2
  have hz' : z ∈ Aᶜ := Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp hz) (aclosed h))
  obtain ⟨a,haA,v,hv,hav⟩ := edge_leaves H hc ha.1 ⟨z,hz'⟩
  let r := (exitNbrs H A a).card
  let B := atomClosed H A \ A
  have hr : 0 < r := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hav⟩⟩
  have row (x : X) (hx : x ∈ A) : r ≤ (B.bipartiteAbove H.Adj x).card := by
    obtain ⟨e,he⟩ := ht a x
    have hxIm : x ∈ A.image e := Finset.mem_image.mpr ⟨a,haA,he⟩
    have hsame := hb e ⟨x,Finset.mem_inter.mpr ⟨hx,hxIm⟩⟩
    have hdeg := exit_aut H A a e
    rw [he, hsame] at hdeg
    change (exitNbrs H A a).card ≤ _
    rw [← hdeg]
    apply Finset.card_le_card
    intro w hw
    obtain ⟨ho,he'⟩ := (Finset.mem_filter.mp hw).2
    exact (Finset.mem_bipartiteAbove H.Adj).2 ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨x,hx,he'⟩⟩,ho⟩,he'⟩
  have col (y : X) (hy : y ∈ B) : (A.bipartiteBelow H.Adj y).card ≤ r := by
    obtain ⟨e,he⟩ := ht a y
    have hyIm : y ∈ A.image e := Finset.mem_image.mpr ⟨a,haA,he⟩
    have hdeg := exit_aut H A a e
    rw [he] at hdeg
    change _ ≤ (exitNbrs H A a).card
    rw [← hdeg]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA,he'⟩ := (Finset.mem_bipartiteBelow H.Adj).1 hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,he'.symm⟩
    intro hxIm
    have heq := hb e ⟨x,Finset.mem_inter.mpr ⟨hxA,hxIm⟩⟩
    exact (Finset.mem_sdiff.mp hy).2 (heq ▸ hyIm)
  have hcnt : A.card * r ≤ B.card * r := Finset.card_mul_le_card_mul H.Adj row col
  have hle : A.card ≤ B.card := by
    by_contra! h
    exact (not_lt_of_ge hcnt) (Nat.mul_lt_mul_of_pos_right h hr)
  simpa [B,atomBoundary,Finset.card_sdiff_of_subset aclosed] using hle

/-- Half the minimum degree is a lower bound for every vertex separator of
a finite connected vertex-transitive graph. The inequalities use the actual
set of removed vertices, including removals outside the two remaining sides. -/
theorem transitive_univ_separator_bound (H : SimpleGraph X) (hc : H.Connected)
    (ht : ∀ x y, ∃ e : H ≃g H, e x = y) (k : ℕ)
    (hd : ∀ x, k ≤ (Finset.univ.filter (H.Adj x)).card) :
    BlockSeparatorBound H.Adj Finset.univ (k : ℝ) := by
  classical
  intro S T D hpart hdis hS hT hno
  let U := S \ D
  have hU : AtomEligible H U := by
    obtain ⟨t,ht0⟩ := hT
    refine ⟨hS,⟨t,Finset.mem_compl.mpr ?_⟩⟩
    intro h
    rcases (Finset.mem_filter.mp h).2 with hS' | ⟨x,hx,he⟩
    · exact Finset.disjoint_left.mp hdis (Finset.mem_sdiff.mp hS').1 (Finset.mem_sdiff.mp ht0).1
    · exact hno x hx t ht0 he
  have hsub : atomClosed H U ⊆ U ∪ D := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with h | ⟨x,hx,he⟩
    · exact Finset.mem_union_left _ h
    · by_cases hyD : y ∈ D
      · exact Finset.mem_union_right _ hyD
      · have hyU : y ∈ S ∪ T := hpart ▸ Finset.mem_univ _
        rcases Finset.mem_union.mp hyU with hS' | hT'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS',hyD⟩)
        · exact False.elim (hno x hx y (Finset.mem_sdiff.mpr ⟨hT',hyD⟩) he)
  obtain ⟨A,ha,hmin,hblock⟩ := exists_min_boundary_atom H U hU
  have hA := block_card_le_vertex_boundary H hc ht A ha hblock
  obtain ⟨x,hx⟩ := ha.1
  have hrow : Finset.univ.filter (H.Adj x) ⊆ atomClosed H A := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨x,hx,(Finset.mem_filter.mp hy).2⟩⟩
  have h1 := (hd x).trans (Finset.card_le_card hrow)
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hAext : A ⊆ atomClosed H A := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hy⟩
  have h3 := Finset.card_le_card hAext
  unfold atomBoundary at hA hmin
  exact_mod_cast (show k ≤ 2 * D.card by omega)

end
end DenseVTSpanning
