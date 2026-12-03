module

public import SL_F03Statements

@[expose] public section

namespace DenseVTSpanning

noncomputable section

/-- The two labels of a lifted vertex are both fixed, or both in a free
two-element orbit. Base transitivity makes the choice uniform across the host. -/
theorem uniform_sheet_type {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)} (hG : Host α G)
    (q : V n → Bool → ℕ)
    (hAut : ∀ (e : Equiv.Perm (V n)), IsAut G e → ∀ u,
      q (e u) true = q (e u) false ↔ q u true = q u false) :
    ∃ p : Bool, ∀ u, p = true ↔ q u true ≠ q u false := by
  classical
  by_cases h : ∃ v, q v true ≠ q v false
  · obtain ⟨v, hv⟩ := h
    refine ⟨true, fun u => ⟨fun _ heq => ?_, fun _ => rfl⟩⟩
    obtain ⟨e, he, hev⟩ := hG.2.1 v u
    exact hv ((hAut e he v).mp (by simpa [hev] using heq))
  · exact ⟨false, fun u => ⟨by simp, fun hu => False.elim (h ⟨u, hu⟩)⟩⟩

private theorem two_sheet_labels (p s t : Bool) (a A b B : ℕ)
    (hpar : a = b ↔ A = B) (hcross : a = B ↔ A = b)
    (hpa : p = true ↔ A ≠ a) (hpb : p = true ↔ B ≠ b) :
    (min A a = min B b ∧
      (p = true → (s = decide (A ≤ a) ↔ t = decide (B ≤ b)))) ↔
    (if s then A else a) = (if t then B else b) := by
  cases p <;> cases s <;> cases t <;>
    by_cases ha : A ≤ a <;> by_cases hb : B ≤ b <;>
    simp [min_def, ha, hb] at hpa hpb ⊢ <;> omega

/-- Project any finite labelling of the double cover for which the sheet flip
preserves equality and which has uniform sheet type. The output is an actual
frozen Partition, indexed surjectively, with exactly the input lifted classes. -/
theorem exists_partition_of_sheet_labels {n : ℕ} (q : V n → Bool → ℕ) (p : Bool)
    (hp : ∀ u, p = true ↔ q u true ≠ q u false)
    (hflip : ∀ u v b c, q u b = q v c ↔ q u (!b) = q v (!c)) :
    ∃ P : Partition n, P.paired = p ∧ Function.Surjective P.block ∧
      ∀ u v b c, SameLift P (u,b) (v,c) ↔ q u b = q v c := by
  classical
  let key (u : V n) := min (q u true) (q u false)
  let K := Finset.univ.image key
  let E := Fintype.equivFin (↥K)
  let label (u : V n) : ↥K := ⟨key u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
  let P : Partition n :=
    ⟨Fintype.card (↥K), fun u => E (label u), p, fun u => decide (q u true ≤ q u false)⟩
  have hkey (u v : V n) : P.block u = P.block v ↔ key u = key v := by
    constructor
    · intro h
      exact congrArg Subtype.val (E.injective h)
    · intro h
      apply congrArg E
      exact Subtype.ext h
  refine ⟨P, rfl, ?_, ?_⟩
  · intro i
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (E.symm i).property
    refine ⟨u, ?_⟩
    change E (label u) = i
    rw [← E.apply_symm_apply i]
    apply congrArg E
    exact Subtype.ext hu
  · intro u v b c
    have hpar := hflip u v false false
    have hcross := hflip u v false true
    have hw := two_sheet_labels p b c (q u false) (q u true) (q v false) (q v true)
      (by simpa using hpar) (by simpa using hcross) (hp u) (hp v)
    change (P.block u = P.block v ∧
      (p = true → (b = decide (q u true ≤ q u false) ↔
        c = decide (q v true ≤ q v false)))) ↔ q u b = q v c
    rw [hkey]
    cases b <;> cases c <;> simpa [key] using hw

private theorem same_coarse_iff_sheet {n : ℕ} (P : Partition n) (u v : V n) :
    P.block u = P.block v ↔ ∃ b, SameLift P (u,false) (v,b) := by
  constructor
  · intro h
    by_cases hs : P.side u = P.side v
    · exact ⟨false, h, fun _ => by rw [hs]⟩
    · refine ⟨true, h, fun _ => ?_⟩
      cases hx : P.side u <;> cases hy : P.side v <;> simp_all
  · rintro ⟨b, h⟩
    exact h.1

private theorem same_sides_iff_sheet {n : ℕ} (P : Partition n) (u v : V n)
    (hp : P.paired = true) (hb : P.block u = P.block v) :
    P.side u = P.side v ↔ SameLift P (u,false) (v,false) := by
  change _ ↔ P.block u = P.block v ∧
    (P.paired = true → (false = P.side u ↔ false = P.side v))
  cases hx : P.side u <;> cases hy : P.side v <;> simp_all

/-- Any base automorphism that preserves every lifted equality preserves the
coarse partition and can only swap the two sides coherently in a block. -/
theorem partition_invariance_of_lift {n : ℕ} (P : Partition n) (e : Equiv.Perm (V n))
    (he : ∀ u v b c, SameLift P (e u,b) (e v,c) ↔ SameLift P (u,b) (v,c))
    (u v : V n) :
    (P.block (e u) = P.block (e v) ↔ P.block u = P.block v) ∧
      (P.paired = true → P.block u = P.block v →
        (P.side (e u) = P.side (e v) ↔ P.side u = P.side v)) := by
  have hb : P.block (e u) = P.block (e v) ↔ P.block u = P.block v := by
    rw [same_coarse_iff_sheet P (e u) (e v), same_coarse_iff_sheet P u v]
    exact exists_congr (fun b => he u v false b)
  refine ⟨hb, fun hp h0 => ?_⟩
  exact (same_sides_iff_sheet P (e u) (e v) hp (hb.mpr h0)).trans
    ((he u v false false).trans (same_sides_iff_sheet P u v hp h0).symm)

/-- Invariant cover-block labels produce the surjective coarse partition,
its coherent sides, and an exact identification of all lifted blocks. -/
theorem project_invariant_cover_labels {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    (hG : Host α G) (q : V n → Bool → ℕ)
    (hflip : ∀ u v b c, q u b = q v c ↔ q u (!b) = q v (!c))
    (hAut : ∀ (e : Equiv.Perm (V n)), IsAut G e → ∀ u v b c,
      q (e u) b = q (e v) c ↔ q u b = q v c) :
    ∃ P : Partition n, Function.Surjective P.block ∧
      (∀ u v b c, SameLift P (u,b) (v,c) ↔ q u b = q v c) ∧
      ∀ (e : Equiv.Perm (V n)), IsAut G e → ∀ u v,
        (P.block (e u) = P.block (e v) ↔ P.block u = P.block v) ∧
        (P.paired = true → P.block u = P.block v →
          (P.side (e u) = P.side (e v) ↔ P.side u = P.side v)) := by
  obtain ⟨p, hp⟩ := uniform_sheet_type hG q (fun e he u => hAut e he u u true false)
  obtain ⟨P, _, hsurj, hclasses⟩ := exists_partition_of_sheet_labels q p hp hflip
  refine ⟨P, hsurj, hclasses, fun e he => ?_⟩
  exact partition_invariance_of_lift P e (fun u v b c =>
    (hclasses (e u) (e v) b c).trans ((hAut e he u v b c).trans (hclasses u v b c).symm))

end

end DenseVTSpanning
