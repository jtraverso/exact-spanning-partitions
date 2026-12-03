module

public import SL_SubRequest

@[expose] public section

namespace DenseVTSpanning

open scoped Classical

noncomputable section

/-- Insert the prescribed branch vertices at both ends of each interior path. -/
theorem subdivision_of_interiorPartition {n h L : ℕ} {G J : SimpleGraph (V n)}
    {H : SimpleGraph (V h)} {F : Finset (V n)} {root : V h → V n}
    {len : V h × V h → ℕ} {left right : EdgeIndex H → V n}
    (hL : 3 ≤ L) (hc : SubCompatible L G H F root len)
    (hl : ∀ e : EdgeIndex H, GoodEdge G J F (root e.val.1) (left e))
    (hr : ∀ e : EdgeIndex H, GoodEdge G J F (right e) (root e.val.2))
    (hp : PhysicalPartition G J (F ∪ Finset.univ.image root)
      (interiorRequest H len left right)) : PhysicalSubdivision G J H F root len := by
  classical
  let d := edgeEnum H
  let R := interiorRequest H len left right
  change PhysicalPartition G J (F ∪ Finset.univ.image root) R at hp
  obtain ⟨W, hWinj, hWcover, hWadj, hWend⟩ := hp
  have order_at (i) : R.order i = len (d i).val - 1 := rfl
  have ends_at (i) :
      2 ≤ R.order i ∧
      (∀ u : Fin (R.order i), u.val = 0 → W i u = left (d i)) ∧
      (∀ v : Fin (R.order i), v.val + 1 = R.order i → W i v = right (d i)) :=
    hWend i
  have order_inv (e : EdgeIndex H) : R.order (d.symm e) = len e.val - 1 := by
    rw [order_at, d.apply_symm_apply]
  have hlen (e : EdgeIndex H) : 4 ≤ len e.val := by
    have he := hc.2.2.2.1 e.val e.property
    omega
  -- Reading at a natural index keeps reindexing independent of bound proofs.
  let read (i : Fin (Fintype.card (EdgeIndex H))) (t : ℕ) : V n :=
    if ht : t < R.order i then W i ⟨t, ht⟩ else root (d i).val.1
  have read_valid (i) (t : ℕ) (ht : t < R.order i) :
      read i t = W i ⟨t, ht⟩ := by simp [read, ht]
  let inner (e : EdgeIndex H) (t : ℕ) := read (d.symm e) t
  have inner_valid (e : EdgeIndex H) (t : ℕ) (ht : t < len e.val - 1) :
      inner e t = W (d.symm e) ⟨t, by rwa [order_inv]⟩ :=
    read_valid (d.symm e) t (by rwa [order_inv])
  have innerFirst (e : EdgeIndex H) : inner e 0 = left e := by
    have he := hlen e
    rw [inner_valid e 0 (by omega)]
    simpa only [d.apply_symm_apply] using (ends_at (d.symm e)).2.1 ⟨0, by rw [order_inv]; omega⟩ rfl
  have innerLast (e : EdgeIndex H) : inner e (len e.val - 2) = right e := by
    have he := hlen e
    rw [inner_valid e (len e.val - 2) (by omega)]
    simpa only [d.apply_symm_apply] using
      (ends_at (d.symm e)).2.2 ⟨len e.val - 2, by rw [order_inv]; omega⟩ (by change len e.val - 2 + 1 = R.order (d.symm e); rw [order_inv]; omega)
  have clean (e : EdgeIndex H) (t : ℕ) (ht : t < len e.val - 1) :
      inner e t ∉ F ∪ Finset.univ.image root :=
    (hWcover _).2 ⟨_, _, (inner_valid e t ht).symm⟩
  have inner_inj (e f : EdgeIndex H) (s t : ℕ) (hs : s < len e.val - 1)
      (ht : t < len f.val - 1) (heq : inner e s = inner f t) : e = f ∧ s = t := by
    rw [inner_valid e s hs, inner_valid f t ht] at heq
    let a : Sigma (fun i => Fin (R.order i)) := ⟨d.symm e, ⟨s, by rwa [order_inv]⟩⟩
    let b : Sigma (fun i => Fin (R.order i)) := ⟨d.symm f, ⟨t, by rwa [order_inv]⟩⟩
    have hab : a = b := hWinj (show W a.1 a.2 = W b.1 b.2 from heq)
    exact ⟨d.symm.injective (congrArg Sigma.fst hab),
      congrArg (fun z : Sigma (fun i => Fin (R.order i)) => z.2.val) hab⟩
  have step (e : EdgeIndex H) (s t : ℕ) (ht : t < len e.val - 1) (hst : s + 1 = t) :
      GoodEdge G J F (inner e s) (inner e t) := by
    have hs : s < len e.val - 1 := by omega
    rw [inner_valid e s hs, inner_valid e t ht]
    obtain ⟨ha, hb, hg, hj⟩ := hWadj (d.symm e)
      ⟨s, by rwa [order_inv]⟩ ⟨t, by rwa [order_inv]⟩ hst
    exact ⟨fun hv => ha (Finset.mem_union_left _ hv),
      fun hv => hb (Finset.mem_union_left _ hv), hg, hj⟩
  let path (e : EdgeIndex H) (i : Fin (len e.val + 1)) : V n :=
    if i.val = 0 then root e.val.1 else if i.val = len e.val then root e.val.2
    else inner e (i.val - 1)
  have start_at (e : EdgeIndex H) (i : Fin (len e.val + 1)) (hi : i.val = 0) :
      path e i = root e.val.1 := by simp only [path, if_pos hi]
  have end_at (e : EdgeIndex H) (i : Fin (len e.val + 1)) (hi : i.val = len e.val) :
      path e i = root e.val.2 := by
    have he := hlen e
    have hi' : i.val ≠ 0 := by omega
    simp only [path, if_neg hi', if_pos hi]
  have inside_at (e : EdgeIndex H) (i : Fin (len e.val + 1)) (hi : 0 < i.val)
      (hi' : i.val < len e.val) : path e i = inner e (i.val - 1) := by
    simp only [path, if_neg (ne_of_gt hi), if_neg (ne_of_lt hi')]
  have avoids (e : EdgeIndex H) (i : Fin (len e.val + 1)) (hi : 0 < i.val)
      (hi' : i.val < len e.val) (u : V h) : path e i ≠ root u := by
    rw [inside_at e i hi hi']
    intro heq
    apply clean e (i.val - 1) (by omega)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, heq.symm⟩)
  have disjoint (e f : EdgeIndex H) (i : Fin (len e.val + 1)) (j : Fin (len f.val + 1))
      (hi : 0 < i.val) (hi' : i.val < len e.val) (hj : 0 < j.val) (hj' : j.val < len f.val)
      (heq : path e i = path f j) : e = f ∧ i.val = j.val := by
    rw [inside_at e i hi hi', inside_at f j hj hj'] at heq
    obtain ⟨hef, ht⟩ := inner_inj e f (i.val - 1) (j.val - 1) (by omega) (by omega) heq
    exact ⟨hef, by omega⟩
  have positions {m : ℕ} (i : Fin (m + 1)) : i.val = 0 ∨ i.val = m ∨
      (0 < i.val ∧ i.val < m) := by
    have hi := i.isLt
    omega
  refine ⟨path, ?_, fun e i => ⟨start_at e i, end_at e i⟩, ?_, avoids, disjoint, ?_⟩
  · intro e i j heq
    have ordered : e.val.1 < e.val.2 ∧ H.Adj e.val.1 e.val.2 := by
      simpa [EdgePairs] using e.property
    have hne : root e.val.1 ≠ root e.val.2 := fun h => ordered.1.ne (hc.2.1 h)
    apply Fin.ext
    rcases positions i with hi | hi | ⟨hi, hi'⟩ <;>
      rcases positions j with hj | hj | ⟨hj, hj'⟩
    · exact hi.trans hj.symm
    · exact (hne ((start_at e i hi).symm.trans (heq.trans (end_at e j hj)))).elim
    · exact (avoids e j hj hj' _ (heq.symm.trans (start_at e i hi))).elim
    · exact (hne ((start_at e j hj).symm.trans (heq.symm.trans (end_at e i hi)))).elim
    · exact hi.trans hj.symm
    · exact (avoids e j hj hj' _ (heq.symm.trans (end_at e i hi))).elim
    · exact (avoids e i hi hi' _ (heq.trans (start_at e j hj))).elim
    · exact (avoids e i hi hi' _ (heq.trans (end_at e j hj))).elim
    · exact (disjoint e e i j hi hi' hj hj' heq).2
  · intro e i j hij
    have hbound := j.isLt
    have he := hlen e
    by_cases hz : i.val = 0
    · have hj : j.val = 1 := by omega
      rw [start_at e i hz, inside_at e j (by omega) (by omega), hj]
      simpa only [Nat.sub_self, innerFirst] using hl e
    · by_cases hend : j.val = len e.val
      · rw [inside_at e i (by omega) (by omega), end_at e j hend,
          show i.val - 1 = len e.val - 2 by omega, innerLast]
        exact hr e
      · rw [inside_at e i (by omega) (by omega), inside_at e j (by omega) (by omega)]
        exact step e (i.val - 1) (j.val - 1) (by omega) (by omega)
  · intro v
    constructor
    · intro hv
      by_cases hvroot : v ∈ Finset.univ.image root
      · obtain ⟨u, _, huv⟩ := Finset.mem_image.mp hvroot
        exact Or.inl ⟨u, huv⟩
      · have hoff : v ∉ F ∪ Finset.univ.image root := by simpa only [Finset.mem_union, not_or] using And.intro hv hvroot
        obtain ⟨i, t, hwt⟩ := (hWcover v).1 hoff
        have ht : t.val < len (d i).val - 1 := by simpa only [← order_at] using t.isLt
        let j : Fin (len (d i).val + 1) := ⟨t.val + 1, by omega⟩
        have hj : 0 < j.val := by dsimp [j]; omega
        have hj' : j.val < len (d i).val := by dsimp [j]; omega
        refine Or.inr ⟨d i, j, hj, hj', ?_⟩
        rw [inside_at (d i) j hj hj']
        change read (d.symm (d i)) (t.val + 1 - 1) = v
        rw [d.symm_apply_apply, Nat.add_sub_cancel, read_valid i t.val t.isLt]
        exact hwt
    · rintro (⟨u, rfl⟩ | ⟨e, i, hi, hi', rfl⟩)
      · exact hc.2.2.1 u
      · rw [inside_at e i hi hi']
        exact fun hv => clean e (i.val - 1) (by omega) (Finset.mem_union_left _ hv)

end

end DenseVTSpanning
