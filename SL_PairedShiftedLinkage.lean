module

public import SL_RestoreShiftedVisits

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- A simple spanning physical path family with its ordered visit endpoints. -/
def PhysicalVisitLinkage {I V : Type*} (edge : V → V → Prop) (layer : Finset V)
    (start finish : I → V) : Prop :=
  ∃ p : I → List V, (∀ j, (p j).IsChain edge ∧ (p j).Nodup ∧
    (p j).head? = some (start j) ∧ (p j).getLast? = some (finish j)) ∧
    (∀ j u, u ∈ p j → u ∈ layer) ∧ (∀ u ∈ layer, ∃! j, u ∈ p j)

/-- An undirected opposite-side router may require its first end on the false
sheet in every visit. Reverse precisely the paths whose prescribed order differs. -/
theorem orient_opposite_visit_linkage {I V : Type*} (layer : Finset V) (side : V → Bool)
    (edge : V → V → Prop) (symm : ∀ u v, edge u v → edge v u)
    (ends : I × Bool ↪ ↥layer) (opp : ∀ i, side (ends (i,false)).val ≠ side (ends (i,true)).val)
    (route : ∀ e : I × Bool ↪ ↥layer, (∀ j s, side (e (j,s)).val = s) →
      PhysicalVisitLinkage edge layer (fun j => (e (j,false)).val) (fun j => (e (j,true)).val)) :
    PhysicalVisitLinkage edge layer (fun j => (ends (j,false)).val) (fun j => (ends (j,true)).val) := by
  classical
  let flip (w : I × Bool) : I × Bool :=
    (w.1,if side (ends (w.1,false)).val then !w.2 else w.2)
  have invol : Function.LeftInverse flip flip := by
    rintro ⟨j,s⟩
    cases hs : side (ends (j,false)).val <;> simp [flip,hs]
  let e := (⟨flip,invol.injective⟩ : I × Bool ↪ I × Bool).trans ends
  have whereSide (j s) : side (e (j,s)).val = s := by
    have ho := opp j
    cases h : side (ends (j,false)).val <;> cases h' : side (ends (j,true)).val <;>
      cases s <;> simp_all [e,flip]
  obtain ⟨p,hp,inside,cover⟩ := route e whereSide
  let paths (j : I) := if side (ends (j,false)).val then (p j).reverse else p j
  have mem (j : I) (v : V) : v ∈ paths j ↔ v ∈ p j := by
    cases hs : side (ends (j,false)).val <;> simp [paths,hs]
  refine ⟨paths,?_,fun j v h => inside j v ((mem j v).mp h),?_⟩
  · intro j
    obtain ⟨hc,hn,hf,hl⟩ := hp j
    cases hs : side (ends (j,false)).val with
    | false => simpa [paths,hs,e,flip] using And.intro hc (And.intro hn (And.intro hf hl))
    | true =>
      have rev : (p j).reverse.IsChain edge :=
        List.isChain_reverse.mpr (hc.imp (fun {u v} h => symm u v h))
      refine ⟨by simpa [paths,hs] using rev,by simpa [paths,hs] using hn,?_,?_⟩
      · simpa [paths,hs,e,flip] using hl
      · simpa [paths,hs,e,flip] using hf
  · intro v hv
    obtain ⟨j,hj,unique⟩ := cover v hv
    exact ⟨j,(mem j v).mpr hj,fun k hk => unique k ((mem k v).mp hk)⟩

/-- Choose distinct physical neighbours for all same-side visits, delete one
original start per such pair, solve on the balanced sublayer with its complete
sample still present, and restore a simple path for every original ordered pair. -/
theorem paired_shifted_visit_linkage {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (layer sample : Finset V) (side : V → Bool) (edge : V → V → Prop)
    (symm : ∀ u v, edge u v → edge v u) (hsample : sample ⊆ layer)
    (ends : I × Bool ↪ ↥layer) (free : ∀ j, (ends (j,false)).val ∉ sample)
    (balance : ((layer.filter (fun v => side v = true)).card:ℤ) -
        ((layer.filter (fun v => side v = false)).card:ℤ) =
      ((Finset.univ.filter (fun j => side (ends (j,false)).val = true ∧ side (ends (j,true)).val = true)).card:ℤ) -
        ((Finset.univ.filter (fun j => side (ends (j,false)).val = false ∧ side (ends (j,true)).val = false)).card:ℤ))
    (degree : ∀ j, side (ends (j,false)).val = side (ends (j,true)).val →
      (Finset.univ.image (fun w => (ends w).val)).card +
        (Finset.univ.filter (fun k => side (ends (k,false)).val = side (ends (k,true)).val)).card ≤
      (sample.filter (fun v => side v ≠ side (ends (j,false)).val ∧ edge (ends (j,false)).val v)).card)
    (route : ∀ rem : Finset V, rem ⊆ layer → sample ⊆ rem →
      (rem.filter (fun v => side v = true)).card = (rem.filter (fun v => side v = false)).card →
      ∀ e : I × Bool ↪ ↥rem, (∀ j s, side (e (j,s)).val = s) →
        PhysicalVisitLinkage edge rem (fun j => (e (j,false)).val) (fun j => (e (j,true)).val)) :
    PhysicalVisitLinkage edge layer (fun j => (ends (j,false)).val) (fun j => (ends (j,true)).val) := by
  classical
  let start (j : I) := (ends (j,false)).val
  let finish (j : I) := (ends (j,true)).val
  let shifted := Finset.univ.filter (fun j => side (start j) = side (finish j))
  let terminals := Finset.univ.image (fun w => (ends w).val)
  let y (j : ↥shifted) := start j.val
  have sy : Function.Injective start := fun _ _ h => congrArg Prod.fst (ends.injective (Subtype.ext h))
  have yInj : Function.Injective y := sy.comp Subtype.val_injective
  have sdeg (j : ↥shifted) : terminals.card + Fintype.card ↥shifted ≤
      (sample.filter (fun v => side v ≠ side (y j) ∧ edge (y j) v)).card := by
    simpa only [Fintype.card_coe] using degree j.val (Finset.mem_filter.mp j.property).2
  obtain ⟨z,inj,hz⟩ := reserve_distinct_shift_neighbors sample terminals side edge y sdeg
  have count (s : Bool) :
      (Finset.univ.filter (fun j : ↥shifted => side (y j) = s)).card =
        (Finset.univ.filter (fun j : I => side (start j) = s ∧ side (finish j) = s)).card := by
    let inc : ↥shifted ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
    have eq : (Finset.univ.filter (fun j : ↥shifted => side (y j) = s)).map inc =
        Finset.univ.filter (fun j : I => side (start j) = s ∧ side (finish j) = s) := by
      ext j
      constructor
      · intro h
        obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp h
        have h₁ := (Finset.mem_filter.mp hk).2
        have h₂ := (Finset.mem_filter.mp k.property).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂.symm.trans h₁⟩
      · intro h
        obtain ⟨hs,ht⟩ := (Finset.mem_filter.mp h).2
        have hm : j ∈ shifted := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs.trans ht.symm⟩
        exact Finset.mem_map.mpr ⟨⟨j,hm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
    simpa only [Finset.card_map] using congrArg Finset.card eq
  have paid : (layer.filter (fun v => side v = true)).card +
      (Finset.univ.filter (fun j : ↥shifted => side (y j) = false)).card =
      (layer.filter (fun v => side v = false)).card +
      (Finset.univ.filter (fun j : ↥shifted => side (y j) = true)).card := by
    rw [count false,count true]
    change _ = ((Finset.univ.filter (fun j : I => side (start j) = true ∧ side (finish j) = true)).card:ℤ) -
      ((Finset.univ.filter (fun j : I => side (start j) = false ∧ side (finish j) = false)).card:ℤ) at balance
    omega
  let rem := layer \ shifted.image start
  have img : Finset.univ.image y = shifted.image start := by
    ext u
    constructor
    · intro hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩
    · intro hu
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩
  have result := balance_after_terminal_shifts layer sample side y yInj
    (fun j => (ends (j.val,false)).property) hsample (fun j => free j.val) paid
  dsimp only at result
  rw [img] at result
  let active (w : I × Bool) : Prop := w.2 = false ∧ w.1 ∈ shifted
  let val (w : I × Bool) := if h : active w then z ⟨w.1,h.2⟩ else (ends w).val
  have original (w : I × Bool) : (ends w).val ∈ terminals := Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  have valInj : Function.Injective val := by
    intro a b he
    by_cases ha : active a <;> by_cases hb : active b
    · simp only [val,dif_pos ha,dif_pos hb] at he
      exact Prod.ext (congrArg Subtype.val (inj he)) (ha.1.trans hb.1.symm)
    · simp only [val,dif_pos ha,dif_neg hb] at he
      exact ((hz ⟨a.1,ha.2⟩).2.1 (he.symm ▸ original b)).elim
    · simp only [val,dif_neg ha,dif_pos hb] at he
      exact ((hz ⟨b.1,hb.2⟩).2.1 (he ▸ original a)).elim
    · simp only [val,dif_neg ha,dif_neg hb] at he
      exact ends.injective (Subtype.ext he)
  have loc (w : I × Bool) : val w ∈ rem := by
    by_cases h : active w
    · simp only [val,dif_pos h]
      exact result.2 (hz _).1
    · simp only [val,dif_neg h]
      refine Finset.mem_sdiff.mpr ⟨(ends w).property,?_⟩
      intro ho
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp ho
      have eq : (j,false) = w := ends.injective (Subtype.ext he)
      exact h (eq ▸ (show active (j,false) from ⟨rfl,hj⟩))
  let targets : I × Bool ↪ ↥rem := ⟨fun w => ⟨val w,loc w⟩,
    fun _ _ h => valInj (congrArg (fun u : ↥rem => u.val) h)⟩
  have finalEnd (j : I) : val (j,true) = finish j := by simp [val,active,finish]
  have raw (j : I) (hj : j ∉ shifted) : val (j,false) = start j := by simp [val,active,hj,start]
  have repl (j : I) (hj : j ∈ shifted) : val (j,false) = z ⟨j,hj⟩ := by simp [val,active,hj]
  have opp (j : I) : side (targets (j,false)).val ≠ side (targets (j,true)).val := by
    change side (val (j,false)) ≠ side (val (j,true))
    rw [finalEnd]
    by_cases hj : j ∈ shifted
    · rw [repl j hj,← (Finset.mem_filter.mp hj).2]
      exact (hz _).2.2.1
    · rw [raw j hj]
      exact fun he => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  obtain ⟨p,hp,inside,cover⟩ := orient_opposite_visit_linkage rem side edge symm targets opp
    (route rem Finset.sdiff_subset result.2 result.1)
  apply restore_shifted_visit_paths layer shifted start (fun j => val (j,false)) finish edge p
    (fun j _ => (ends (j,false)).property) sy
  · intro j hj
    rw [repl j hj]
    exact (hz ⟨j,hj⟩).2.2.2
  · intro j
    obtain ⟨hc,hn,hf,hl⟩ := hp j
    change (p j).head? = some (val (j,false)) at hf
    change (p j).getLast? = some (val (j,true)) at hl
    rw [finalEnd] at hl
    refine ⟨hc,hn,?_,hl⟩
    by_cases hj : j ∈ shifted
    · simpa only [if_pos hj] using hf
    · simpa only [if_neg hj,raw j hj] using hf
  · exact inside
  · exact cover

end
end DenseVTSpanning
