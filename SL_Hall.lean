module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Finite matching of cycle-opening arcs to distinct ladders.
No Hamilton theorem, routing theorem, or expansion hypothesis is imported. -/

public section

namespace DenseVTSpanning

/-- Match each demand to a port and an allowed opening. Each opening belongs to
at most one demand. Distinct opening heads cost distinct ambient outneighbours
of a port. Neither cyclic order nor the availability of other host arcs is needed. -/
theorem matchOpeningsToPorts
    {C A P V : Type*} [Finite C] [DecidableEq A] [DecidableEq P] [DecidableEq V]
    (openings : C → Finset A) (eligible : A → Finset P)
    (head : A → V) (out : P → Finset V) (k q cap : ℕ)
    (hUnique : ∀ {c d a}, a ∈ openings c → a ∈ openings d → c = d)
    (hHead : Function.Injective head)
    (hMin : ∀ c, k ≤ (openings c).card)
    (hCover : ∀ a, q ≤ (eligible a).card)
    (hOut : ∀ a p, p ∈ eligible a → head a ∈ out p)
    (hMax : ∀ p, (out p).card ≤ cap)
    (hPos : 0 < cap) (hEnough : cap ≤ k * q) :
    ∃ (port : C → P) (cut : C → A), Function.Injective port ∧
      ∀ c, cut c ∈ openings c ∧ port c ∈ eligible (cut c) := by
  classical
  let near : C → Finset P := fun c => (openings c).biUnion eligible
  have hall : ∀ s : Finset C, s.card ≤ (s.biUnion near).card := by
    intro s
    let u := s.biUnion openings
    let t := s.biUnion near
    let inc : C → A → Prop := fun c a => a ∈ openings c
    let hit : A → P → Prop := fun a p => p ∈ eligible a
    have hFirst : s.card * k ≤ u.card * 1 := by
      apply Finset.card_mul_le_card_mul inc
      · intro c hc
        apply (hMin c).trans
        apply Finset.card_le_card
        intro a ha
        exact (Finset.mem_bipartiteAbove inc).2
          ⟨Finset.mem_biUnion.mpr ⟨c, hc, ha⟩, ha⟩
      · intro a _
        apply Finset.card_le_one.mpr
        intro c hc d hd
        exact hUnique ((Finset.mem_bipartiteBelow inc).1 hc).2
          ((Finset.mem_bipartiteBelow inc).1 hd).2
    have hSize : s.card * k ≤ u.card := by simpa using hFirst
    have hSecond : u.card * q ≤ t.card * cap := by
      apply Finset.card_mul_le_card_mul hit
      · intro a ha
        obtain ⟨c,hc,hac⟩ := Finset.mem_biUnion.mp ha
        apply (hCover a).trans
        apply Finset.card_le_card
        intro p hp
        exact (Finset.mem_bipartiteAbove hit).2
          ⟨Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_biUnion.mpr ⟨a,hac,hp⟩⟩, hp⟩
      · intro p _
        let below := u.bipartiteBelow hit p
        calc
          below.card = (below.image head).card :=
            (Finset.card_image_of_injective below hHead).symm
          _ ≤ (out p).card := by
            apply Finset.card_le_card
            intro v hv
            obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
            exact hOut a p ((Finset.mem_bipartiteBelow hit).1 ha).2
          _ ≤ cap := hMax p
    have hTotal : s.card * cap ≤ t.card * cap := calc
      s.card * cap ≤ s.card * (k * q) := Nat.mul_le_mul_left _ hEnough
      _ = (s.card * k) * q := (Nat.mul_assoc _ _ _).symm
      _ ≤ u.card * q := Nat.mul_le_mul_right _ hSize
      _ ≤ t.card * cap := hSecond
    change s.card ≤ t.card
    by_contra hn
    exact (not_lt_of_ge hTotal) (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) hPos)
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  have hw : ∀ c, ∃ a ∈ openings c, f c ∈ eligible a := fun c =>
    Finset.mem_biUnion.mp (hmem c)
  let g : C → A := fun c => Classical.choose (hw c)
  exact ⟨f,g,hf,fun c => Classical.choose_spec (hw c)⟩

/-- Physical arc interface. A chosen cycle arc goes from its tail to its head.
The broken cycle starts at that head and ends at that tail, so two further
actual arcs link it to the assigned ladder. The cap uses its ambient start vertex. -/
theorem matchCycleArcsToLadders
    {C A P V : Type*} [Finite C] [Fintype P] [Fintype V]
    [DecidableEq A] [DecidableEq P] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (arcs : C → Finset A) (head tail : A → V) (entry exit : P → V)
    (k q cap : ℕ)
    (hUnique : ∀ {c d e}, e ∈ arcs c → e ∈ arcs d → c = d)
    (hHead : Function.Injective head)
    (hArc : ∀ c e, e ∈ arcs c → D (tail e) (head e))
    (hMin : ∀ c, k ≤ (arcs c).card)
    (hCover : ∀ e, q ≤ (Finset.univ.filter
      (fun p => D (entry p) (head e) ∧ D (tail e) (exit p))).card)
    (hMax : ∀ p, (Finset.univ.filter (D (entry p))).card ≤ cap)
    (hPos : 0 < cap) (hEnough : cap ≤ k * q) :
    ∃ (ladder : C → P) (cut : C → A), Function.Injective ladder ∧
      ∀ c, cut c ∈ arcs c ∧ D (tail (cut c)) (head (cut c)) ∧
        D (entry (ladder c)) (head (cut c)) ∧ D (tail (cut c)) (exit (ladder c)) := by
  let eligible : A → Finset P := fun e => Finset.univ.filter
    (fun p => D (entry p) (head e) ∧ D (tail e) (exit p))
  let out : P → Finset V := fun p => Finset.univ.filter (D (entry p))
  have hOut : ∀ e p, p ∈ eligible e → head e ∈ out p := by
    intro e p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  obtain ⟨f,g,hf,hg⟩ := matchOpeningsToPorts arcs eligible head out k q cap
    hUnique hHead hMin hCover hOut hMax hPos hEnough
  refine ⟨f,g,hf,?_⟩
  intro c
  obtain ⟨hArcMem,hCoverMem⟩ := hg c
  exact ⟨hArcMem,hArc c _ hArcMem,(Finset.mem_filter.mp hCoverMem).2⟩

end DenseVTSpanning
