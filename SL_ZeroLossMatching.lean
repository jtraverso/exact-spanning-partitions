module

public import SL_F03Statements

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Endpoints of a (possibly empty) prescribed edge set. -/
def matchedVertices {n : ℕ} (M : SimpleGraph (V n)) : Finset (V n) := by
  classical
  exact Finset.univ.filter (fun x => ∃ y, M.Adj x y)

private def alternate {q : ℕ} (evenQ : q % 2 = 0) (i : Fin q) : Fin q :=
  if h : i.val % 2 = 0 then ⟨i.val+1, by have := i.isLt; omega⟩
  else ⟨i.val-1, by have := i.isLt; omega⟩

private theorem alternate_twice {q : ℕ} (hq : q % 2 = 0) (i : Fin q) :
    alternate hq (alternate hq i) = i := by
  apply Fin.ext
  by_cases hi : i.val % 2 = 0
  · have hn : (i.val + 1) % 2 ≠ 0 := by omega
    simp [alternate, hi, hn]
  · have hp : (i.val - 1) % 2 = 0 := by omega
    simp [alternate, hi, hp] <;> omega

private theorem alternate_step {q : ℕ} (hq : q % 2 = 0) (i : Fin q) :
    i.val+1 = (alternate hq i).val ∨ (alternate hq i).val+1 = i.val := by
  unfold alternate
  split <;> simp_all <;> omega

private theorem goodEdge_reverse {n : ℕ} {G J : SimpleGraph (V n)}
    {F : Finset (V n)} {x y : V n} (h : GoodEdge G J F x y) :
    GoodEdge G J F y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun a => h.2.2.2 a.symm⟩

/-- Consecutive pairs in an even spanning vertex ordering form a physical
graph with a unique neighbor at every surviving vertex. -/
private theorem pair_even_order {n q : ℕ} {G J : SimpleGraph (V n)}
    {F : Finset (V n)} (hq : q % 2 = 0) (w : Fin q → V n)
    (inj : Function.Injective w) (covers : ∀ x, x ∉ F ↔ ∃ i, w i = x)
    (step : ∀ i j : Fin q, i.val+1 = j.val → GoodEdge G J F (w i) (w j)) :
    ∃ D : SimpleGraph (V n),
      (∀ x y, D.Adj x y → GoodEdge G J F x y) ∧
      (∀ x, x ∉ F → ∃! y, D.Adj x y) := by
  let D : SimpleGraph (V n) := {
    Adj := fun x y => ∃ i, w i = x ∧ w (alternate hq i) = y
    symm := by
      constructor
      rintro x y ⟨i, rfl, rfl⟩
      exact ⟨alternate hq i, rfl, congrArg w (alternate_twice hq i)⟩
    loopless := by
      constructor
      intro x
      rintro ⟨i, hi, hj⟩
      have eq := congrArg Fin.val (inj (hj.trans hi.symm))
      rcases alternate_step hq i with h | h <;> omega }
  refine ⟨D, ?_, ?_⟩
  · rintro x y ⟨i, rfl, rfl⟩
    rcases alternate_step hq i with h | h
    · exact step i _ h
    · exact goodEdge_reverse (step _ i h)
  · intro x hx
    obtain ⟨i, rfl⟩ := (covers x).mp hx
    refine ⟨w (alternate hq i), ⟨i, rfl, rfl⟩, ?_⟩
    rintro y ⟨j, hj, rfl⟩
    rw [inj hj]

/-- Charge both endpoints of each prescribed edge as faults, route one even
cycle on the remaining vertices, take consecutive pairs there, and reinsert
the prescribed edges. The graph Q extends M and has exactly one neighbor at
every vertex outside F. -/
theorem zero_loss_matching_of_routesAt {n L : ℕ} {ε : ℝ} {P : Partition n}
    {G J M : SimpleGraph (V n)} {F : Finset (V n)}
    (route : RoutesAt ε L G P)
    (edges : ∀ x y, M.Adj x y → GoodEdge G J F x y)
    (uniqueM : ∀ x y z, M.Adj x y → M.Adj x z → y = z)
    (budget : Budget ε P G (F ∪ matchedVertices M) J 0)
    (room : L ≤ n - (F ∪ matchedVertices M).card)
    (evenQ : (n - (F ∪ matchedVertices M).card) % 2 = 0)
    (balanced : ∀ s, Colouring G s → Imbalance (F ∪ matchedVertices M) s = 0) :
    ∃ Q : SimpleGraph (V n), M ≤ Q ∧
      (∀ x y, Q.Adj x y → GoodEdge G J F x y) ∧
      (∀ x, x ∉ F → ∃! y, Q.Adj x y) := by
  classical
  let T := F ∪ matchedVertices M
  let q := n - T.card
  let R : Request n 1 := ⟨fun _ => q, fun _ => none⟩
  have cardT : T.card ≤ n := by simpa using Finset.card_le_univ T
  have compat : Compatible G T L R := by
    refine ⟨by decide, fun _ => room, ?_, ?_, ?_, ?_⟩
    · change (∑ _i : Fin 1, q) + T.card = n
      simpa [q] using Nat.sub_add_cancel cardT
    · simp [Terminals, R, List.ofFn_succ]
    · simp [Terminals, R, List.ofFn_succ]
    · intro s hs
      exact ⟨fun _ => evenQ, by simp [EndpointSign, R, balanced s hs, T]⟩
  obtain ⟨w, inj, covers, step, _⟩ := route T J budget 1 R compat
  have winj : Function.Injective (w 0) := by
    intro i j hij
    have eq := @inj ⟨0, i⟩ ⟨0, j⟩ hij
    simpa using eq
  have wcovers (x : V n) : x ∉ T ↔ ∃ i, w 0 i = x := by
    constructor
    · intro hx
      obtain ⟨a, i, hi⟩ := (covers x).mp hx
      have ha : a = 0 := Subsingleton.elim _ _
      subst a
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact (covers x).mpr ⟨0, i, hi⟩
  obtain ⟨D, safeD, totalD⟩ := pair_even_order evenQ (w 0) winj wcovers (step 0)
  have endpoint (x y : V n) (h : M.Adj x y) : x ∈ T := by
    apply Finset.mem_union_right
    simpa [matchedVertices] using (show ∃ z, M.Adj x z from ⟨y, h⟩)
  have safe (x y : V n) (h : D.Adj x y) := safeD x y h
  refine ⟨M ⊔ D, le_sup_left, ?_, ?_⟩
  · intro x y h
    rcases h with hm | hd
    · exact edges x y hm
    · obtain ⟨hx, hy, hg, hj⟩ := safe x y hd
      exact ⟨fun hh => hx (Finset.mem_union_left _ hh),
        fun hh => hy (Finset.mem_union_left _ hh), hg, hj⟩
  · intro x hx
    by_cases h : ∃ y, M.Adj x y
    · obtain ⟨y, hy⟩ := h
      refine ⟨y, Or.inl hy, ?_⟩
      intro z hz
      rcases hz with hm | hd
      · exact uniqueM x z y hm hy
      · exact ((safe x z hd).1 (endpoint x y hy)).elim
    · have free : x ∉ T := by simpa [T, matchedVertices, hx] using h
      obtain ⟨y, hy, only⟩ := totalD x free
      refine ⟨y, Or.inr hy, ?_⟩
      intro z hz
      rcases hz with hm | hd
      · exact (h ⟨z, hm⟩).elim
      · exact only z hd

end
end DenseVTSpanning
