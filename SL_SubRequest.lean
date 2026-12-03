module

public import SL_Incidence

@[expose] public section

/-! Form the routing request on the complement of the prescribed branch vertices. -/

namespace DenseVTSpanning

open scoped BigOperators Classical

noncomputable section

/-- Index the increasing target edges by the finite ordinal required by a request. -/
def edgeEnum {h : ℕ} (H : SimpleGraph (V h)) :
    Fin (Fintype.card (EdgeIndex H)) ≃ EdgeIndex H :=
  (Fintype.equivFin _).symm

/-- The two actual neighbours chosen at an edge's roots are the first and last
vertices of the path through its interior. -/
def interiorRequest {n h : ℕ} (H : SimpleGraph (V h)) (len : V h × V h → ℕ)
    (left right : EdgeIndex H → V n) : Request n (Fintype.card (EdgeIndex H)) where
  order i := len (edgeEnum H i).val - 1
  ends i := some (left (edgeEnum H i), right (edgeEnum H i))

private theorem edgeEnum_sum {h : ℕ} {M : Type*} [AddCommMonoid M]
    (H : SimpleGraph (V h)) (w : V h × V h → M) :
    (∑ i, w (edgeEnum H i).val) = ∑ e ∈ EdgePairs H, w e :=
  ((edgeEnum H).sum_comp (fun e : EdgeIndex H => w e.val)).trans
    (Finset.sum_subtype (EdgePairs H) (fun _ => Iff.rfl) w).symm

private theorem interior_terminals {n h : ℕ} (H : SimpleGraph (V h))
    (len : V h × V h → ℕ) (left right : EdgeIndex H → V n) :
    Terminals (interiorRequest H len left right) =
      (List.ofFn (fun i => edgeEnum H i)).flatMap (fun e => [left e, right e]) := by
  unfold Terminals
  rw [show (interiorRequest H len left right).ends =
      (fun e : EdgeIndex H => some (left e, right e)) ∘ (fun i => edgeEnum H i) from rfl,
    ← List.map_ofFn, List.flatMap_map]

private theorem interior_terminals_nodup {n h : ℕ} (H : SimpleGraph (V h))
    (len : V h × V h → ℕ) (left right : EdgeIndex H → V n)
    (hinj : Function.Injective
      (fun z : EdgeIndex H × Bool => if z.2 then right z.1 else left z.1)) :
    (Terminals (interiorRequest H len left right)).Nodup := by
  let endpoint := (fun z : EdgeIndex H × Bool => if z.2 then right z.1 else left z.1)
  have hmem (e : EdgeIndex H) (x : V n) (hx : x ∈ [left e, right e]) :
      ∃ b : Bool, endpoint (e,b) = x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  rw [interior_terminals, List.nodup_flatMap]
  constructor
  · intro e _
    have hne : left e ≠ right e := by
      intro heq
      have hprod : (e, false) = (e, true) := hinj (show endpoint (e,false) = endpoint (e,true) from heq)
      have hbool : false = true := congrArg Prod.snd hprod
      cases hbool
    simp [hne]
  · apply List.pairwise_ofFn.mpr
    intro i j hij x hxi hxj
    obtain ⟨b, hb⟩ := hmem (edgeEnum H i) x hxi
    obtain ⟨c, hc⟩ := hmem (edgeEnum H j) x hxj
    have hprod : (edgeEnum H i, b) = (edgeEnum H j, c) := hinj (hb.trans hc.symm)
    exact (ne_of_lt hij) ((edgeEnum H).injective (congrArg Prod.fst hprod))

/-- The length, disjoint-terminal and colour constraints on the original
subdivision data give every compatibility condition for the interior paths. -/
theorem interiorRequest_compatible {n h L : ℕ} (G : SimpleGraph (V n))
    (H : SimpleGraph (V h)) (F : Finset (V n)) (root : V h → V n)
    (len : V h × V h → ℕ) (left right : EdgeIndex H → V n) (_hL : 3 ≤ L)
    (hsub : SubCompatible L G H F root len)
    (hinj : Function.Injective
      (fun z : EdgeIndex H × Bool => if z.2 then right z.1 else left z.1))
    (hlF : ∀ e, left e ∉ F ∪ Finset.univ.image root)
    (hrF : ∀ e, right e ∉ F ∪ Finset.univ.image root)
    (hl : ∀ e : EdgeIndex H, G.Adj (root e.val.1) (left e))
    (hr : ∀ e : EdgeIndex H, G.Adj (root e.val.2) (right e)) :
    Compatible G (F ∪ Finset.univ.image root) L (interiorRequest H len left right) := by
  classical
  rcases hsub with ⟨hnonempty, hroot, hsurv, hlen, hsum, hcolour⟩
  have hdis : Disjoint F (Finset.univ.image root) := by
    apply Finset.disjoint_left.2
    intro v hv himage
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp himage
    exact hsurv u hv
  have hcard : (F ∪ Finset.univ.image root).card = F.card + h := by
    rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hroot]
    simp [V]
  refine ⟨?_, ?_, ?_, interior_terminals_nodup H len left right hinj, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hnonempty
    exact Fintype.card_pos_iff.mpr ⟨⟨e, he⟩⟩
  · intro i
    have h := hlen _ (edgeEnum H i).property
    change L ≤ len (edgeEnum H i).val - 1
    omega
  · change (∑ i, (fun e => len e - 1) (edgeEnum H i).val) + _ = n
    rw [edgeEnum_sum H (fun e => len e - 1), hcard]
    omega
  · intro v hv
    rw [interior_terminals] at hv
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hlF e
    · exact hrF e
  · intro s hcol
    obtain ⟨hpar, hweight⟩ := hcolour s hcol
    constructor
    · intro i
      let e := edgeEnum H i
      have hlength := hlen e.val e.property
      exact subdivision_interior_order_parity G s hcol _ _ _ _ (hl e) (hr e)
        (len e.val) (by omega) (hpar e.val e.property)
    · let l (a : V h × V h) := if ha : a ∈ EdgePairs H then left ⟨a, ha⟩ else root a.1
      let r (a : V h × V h) := if ha : a ∈ EdgePairs H then right ⟨a, ha⟩ else root a.2
      have hbal := (subdivision_terminal_balance_iff G H F s hcol root hroot hsurv l r
        (fun a ha => by simpa [l, ha] using hl ⟨a, ha⟩)
        (fun a ha => by simpa [r, ha] using hr ⟨a, ha⟩)).2 hweight
      let w (a : V h × V h) := Sign (s (l a)) + Sign (s (r a))
      calc
        (∑ i, EndpointSign (interiorRequest H len left right) s i) =
            ∑ i, w (edgeEnum H i).val := by
              apply Finset.sum_congr rfl
              intro i _
              simp [w, l, r, EndpointSign, interiorRequest, (edgeEnum H i).property]
        _ = _ := (edgeEnum_sum H w).trans hbal

end

end DenseVTSpanning
