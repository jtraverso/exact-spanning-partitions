module

public import SL_DisjointShortRoutes

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Rotate the vertex list of an actual directed cycle to the distinguished
entry. The result still includes each old vertex with the same multiplicity. -/
theorem cycle_start_at_mark (D : V → V → Prop) (C : List V) (start mark : V)
    (hh : C.head? = some start) (hm : mark ∈ C) (hc : (C ++ [start]).IsChain D) :
    ∃ t : List V, (mark :: t).Perm C ∧ (mark :: (t ++ [mark])).IsChain D := by
  obtain ⟨pre, post, h⟩ := List.append_of_mem hm
  cases pre with
  | nil =>
    have e : C = mark :: post := by simpa using h
    subst C
    have hs : mark = start := by simpa using hh
    exact ⟨post,List.Perm.refl _,by simpa [hs] using hc⟩
  | cons c P =>
    have hs : c = start := by simpa [h] using hh
    let tail := post ++ (c :: P)
    refine ⟨tail, ?_, ?_⟩
    · rw [h]
      change ((mark :: post) ++ (c :: P)).Perm ((c :: P) ++ (mark :: post))
      exact List.perm_append_comm
    · have hcuts := (List.isChain_split (R := D) (l₁ := c :: P) (c := mark)
          (l₂ := post ++ [c])).mp (by
        simpa only [h, ← hs, List.append_assoc, List.cons_append] using hc)
      have hj := (List.isChain_split (R := D) (l₁ := mark :: post) (c := c)
        (l₂ := P ++ [mark])).mpr ⟨by simpa using hcuts.2, by simpa using hcuts.1⟩
      simpa only [tail,List.cons_append,List.append_assoc] using hj

/-- Merging the endpoints uses the first as outgoing representative and the
second as incoming representative. Both projections are physical injections. -/
abbrev EndpointQuotient (b : V) := {v : V // v ≠ b}

def endpointOutgoing (b : V) : EndpointQuotient b ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

def endpointIncoming (a b : V) : EndpointQuotient b ↪ V :=
  (endpointOutgoing b).trans (Equiv.swap a b).toEmbedding

private theorem split_mark_chain {S : Type*} [DecidableEq S] (R : V → V → Prop)
    (D : S → S → Prop) (e : S → V) (m : S) (b : V)
    (hD : ∀ i j, D i j → R (e i) (if j = m then b else e j))
    (a : S) (L : List S) (hm : m ∉ L) (hc : (a :: (L ++ [m])).IsChain D) :
    (e a :: (L.map e ++ [b])).IsChain R := by
  induction L generalizing a with
  | nil =>
    have hd : D a m := List.isChain_pair.mp hc
    simpa using hD a m hd
  | cons c t ih =>
    obtain ⟨hfirst,hrest⟩ := List.isChain_cons_cons.mp hc
    have hne : m ≠ c := fun h => hm (List.mem_cons.mpr (Or.inl h))
    have havoid : m ∉ t := fun h => hm (List.mem_cons.mpr (Or.inr h))
    exact List.isChain_cons_cons.mpr
      ⟨by simpa only [if_neg (Ne.symm hne)] using hD a c hfirst, ih c havoid hrest⟩

/-- A Hamilton cycle of the one-vertex contraction opens into a spanning
simple physical a-to-b path. The input cycle may start at any vertex. -/
theorem open_contracted_hamilton_path (R : V → V → Prop) (a b : V) (hab : a ≠ b)
    (D : EndpointQuotient b → EndpointQuotient b → Prop)
    (hD : ∀ i j, D i j → R (endpointOutgoing b i) (endpointIncoming a b j))
    (C : List (EndpointQuotient b)) (start : EndpointQuotient b)
    (hh : C.head? = some start) (hn : C.Nodup) (hc : (C ++ [start]).IsChain D)
    (cover : ∀ z : EndpointQuotient b, z ∈ C) :
    ∃ t : List V, (a :: (t ++ [b])).IsChain R ∧ (a :: (t ++ [b])).Nodup ∧
      ∀ z : V, z ∈ a :: (t ++ [b]) := by
  let m : EndpointQuotient b := ⟨a, hab⟩
  obtain ⟨tail,hperm,hchain⟩ := cycle_start_at_mark D C start m hh (cover m) hc
  have hnod := hperm.nodup_iff.mpr hn
  have hmap (i j : EndpointQuotient b) (he : D i j) :
      R i.val (if j = m then b else j.val) := by
    have hd := hD i j he
    change R i.val (Equiv.swap a b j.val) at hd
    by_cases hj : j = m
    · subst j
      simpa [m] using hd
    · have ja : j.val ≠ a := fun e => hj (Subtype.ext e)
      simpa only [if_neg hj,Equiv.swap_apply_of_ne_of_ne ja j.property] using hd
  refine ⟨tail.map Subtype.val,split_mark_chain R D Subtype.val m b hmap m tail
    (List.nodup_cons.mp hnod).1 hchain, ?_, ?_⟩
  · change (((m :: tail).map Subtype.val) ++ [b]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hnod.map Subtype.val_injective,by simp,?_⟩
    intro z hz w hw heq
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hz
    have he : w = b := by simpa using hw
    exact j.property (hj.trans (heq.trans he))
  · intro z
    by_cases hz : z = b
    · simp [hz]
    · have hmem := hperm.mem_iff.mpr (cover ⟨z,hz⟩)
      have hmapped : z ∈ (m :: tail).map Subtype.val := List.mem_map.mpr ⟨⟨z,hz⟩,hmem,rfl⟩
      exact List.mem_append_left _ hmapped


/-- The concrete quotient at the residual pair. Its two representatives
differ only at the merged vertex. -/
def onePairIncomingRel {W : Type*} [DecidableEq W] (R : W → W → Prop) (a b : W)
    (i j : EndpointQuotient b) : Prop :=
  i ≠ j ∧ R (endpointOutgoing b i) (endpointIncoming a b j)

def HasPhysicalHamiltonCycle {W : Type*} (R : W → W → Prop) : Prop :=
  ∃ (C : List W) (start : W), C.head? = some start ∧ C.Nodup ∧
    (C ++ [start]).IsChain R ∧ ∀ z, z ∈ C

/-- Restrict to the unused physical set first, then split the only merged
endpoint in its Hamilton cycle. The physical path covers just this set. -/
theorem contracted_residual_pair_path (R : V → V → Prop) (A : Finset V) (a b : V)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hcycle : HasPhysicalHamiltonCycle (onePairIncomingRel
      (fun u v : ↥A => R u.val v.val) (⟨a,ha⟩ : ↥A) (⟨b,hb⟩ : ↥A))) :
    ∃ t : List V, (a :: (t ++ [b])).IsChain R ∧ (a :: (t ++ [b])).Nodup ∧
      ∀ v, v ∈ a :: (t ++ [b]) ↔ v ∈ A := by
  let a' : ↥A := ⟨a,ha⟩
  let b' : ↥A := ⟨b,hb⟩
  let D := onePairIncomingRel (fun u v : ↥A => R u.val v.val) a' b'
  obtain ⟨C,start,hh,hn,hchain,hcover⟩ := hcycle
  obtain ⟨t,ht,htn,htc⟩ := open_contracted_hamilton_path (fun u v : ↥A => R u.val v.val)
    a' b' (fun e => hab (congrArg Subtype.val e)) D (fun _ _ e => e.2) C start hh hn hchain hcover
  let L := a' :: (t ++ [b'])
  have hL : L.map Subtype.val = a :: (t.map Subtype.val ++ [b]) := by simp [L,a',b']
  refine ⟨t.map Subtype.val, ?_, ?_, ?_⟩
  · rw [← hL, List.isChain_map]
    exact ht
  · rw [← hL]
    exact htn.map Subtype.val_injective
  · intro v
    rw [← hL,List.mem_map]
    exact ⟨fun ⟨u,_,he⟩ => he ▸ u.property,
      fun hv => ⟨⟨v,hv⟩,htc ⟨v,hv⟩,rfl⟩⟩

/-- Route all but one pair by disjoint short directed paths. The single
Hamiltonicity input is only for the unused vertex set after contracting the
remaining two endpoints. This also handles a single prescribed pair. -/
theorem local_linkage_via_one_residual_pair {I : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    (R : V → V → Prop) [decR : DecidableRel R] (endpt : I × Bool ↪ V) (a b : V)
    (hab : a ≠ b) (ha : ∀ z, endpt z ≠ a) (hb : ∀ z, endpt z ≠ b)
    (g d τ : ℝ) (h : ℕ) (hm : 0 < Fintype.card V) (hd : 0 < d) (hg : 0 < g)
    (hgt : g ≤ τ) (hdt : d/2 ≤ τ)
    (hcost : ((2+Fintype.card (I × Bool)+Fintype.card I*(h+2) : ℕ) : ℝ) ≤ g*Fintype.card V/2)
    (hr : TwoSidedRectangle R Finset.univ Finset.univ g d τ)
    (hout : ∀ i, 2*τ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (R (endpt (i,false)))).card:ℝ))
    (hin : ∀ v, 2*τ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (hlen : 2 < (h:ℝ)*g) (hq : (h:ℝ)+2 < d*Fintype.card V/2)
    (hHam : ∀ A : Finset V, Fintype.card V ≤ A.card + Fintype.card I*(h+2) →
      ∀ (ha' : a ∈ A) (hb' : b ∈ A), HasPhysicalHamiltonCycle (onePairIncomingRel
        (fun u v : ↥A => R u.val v.val) (⟨a,ha'⟩ : ↥A) (⟨b,hb'⟩ : ↥A))) :
    ∃ (p : I → Fin (h+2) ↪ V) (t : List V),
      (∀ i, p i ⟨0,by omega⟩ = endpt (i,false) ∧ p i ⟨h+1,by omega⟩ = endpt (i,true) ∧
        ∀ u v : Fin (h+2), u.val+1 = v.val → R (p i u) (p i v)) ∧
      (∀ i j, i ≠ j → Disjoint (Finset.univ.image (p i)) (Finset.univ.image (p j))) ∧
      (a :: (t ++ [b])).IsChain R ∧ (a :: (t ++ [b])).Nodup ∧
      ∀ v, v ∈ a :: (t ++ [b]) ↔ ¬ ∃ i u, p i u = v := by
  classical
  have decEq : decR = (fun u v => Classical.propDecidable (R u v)) := Subsingleton.elim _ _
  rw [decEq] at hr hout hin
  let W : Finset V := {a,b}
  let T : Finset V := Finset.univ.image endpt
  have wsize : W.card ≤ 2 := by
    have hs := Finset.card_insert_le a ({b} : Finset V)
    simpa [W] using hs
  have tsize : T.card ≤ Fintype.card (I × Bool) :=
    (Finset.card_image_le.trans_eq Finset.card_univ)
  have live (z : I × Bool) : endpt z ∈ (Finset.univ : Finset V) \ W ∧ endpt z ∈ T := by
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩⟩
    simp [W,ha z,hb z]
  have cap : ((W.card+T.card+Fintype.card I*(h+2):ℕ):ℝ) ≤ g*(Finset.univ : Finset V).card/2 := by
    rw [Finset.card_univ]
    exact (Nat.cast_le.mpr (by omega)).trans hcost
  obtain ⟨p,hp,hdiff⟩ := disjoint_short_routes (fun (_ : I) (_ : ℕ) => R) Finset.univ W T
    (fun i => endpt (i,false)) (fun i => endpt (i,true)) g d τ h (by simpa using hm) hd hg hgt hdt
    cap (fun _ _ => hr) (fun i => by simpa using hout i) (fun _ _ v _ => by simpa using hin v)
    hlen (by simpa using hq) (fun i => live _) (fun i => live _)
    (fun i e => by have he := congrArg Prod.snd (endpt.injective e); simp at he)
  let used (i : I) := Finset.univ.image (p i)
  let K := Finset.univ.biUnion used
  let A := (Finset.univ : Finset V) \ K
  have kmem (v : V) : v ∈ K ↔ ∃ i u, p i u = v := by simp [K,used]
  have alive : a ∈ A ∧ b ∈ A := by
    have avoid (z : V) (hz : z ∈ W) : z ∈ A := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro hbad
      obtain ⟨i,u,he⟩ := (kmem z).mp hbad
      exact (Finset.mem_sdiff.mp ((hp i).1 u)).2 (by simpa only [he] using hz)
    exact ⟨avoid a (by simp [W]), avoid b (by simp [W])⟩
  have kcard : K.card ≤ Fintype.card I*(h+2) := calc
    _ ≤ ∑ i : I, (used i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : I, (h+2) := Finset.sum_le_sum (fun i _ => by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := (p i : Fin (h+2) → V))))
    _ = _ := by simp
  have count : Fintype.card V ≤ A.card + Fintype.card I*(h+2) := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
    change A.card+K.card=(Finset.univ : Finset V).card at hsum
    rw [Finset.card_univ] at hsum
    omega
  obtain ⟨t,ht,htn,htv⟩ := contracted_residual_pair_path R A a b alive.1 alive.2 hab
    (hHam A count alive.1 alive.2)
  refine ⟨p,t,fun i => ⟨(hp i).2.1,(hp i).2.2.1,(hp i).2.2.2.1⟩,?_,ht,htn,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hi
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hj
    by_cases hz : z ∈ T
    · have ui := (hp i).2.2.2.2 u (by simpa only [hu] using hz)
      have vj := (hp j).2.2.2.2 v (by simpa only [hv] using hz)
      rw [hu] at ui
      rw [hv] at vj
      rcases ui with ui|ui <;> rcases vj with vj|vj <;>
        exact hij (congrArg Prod.fst (endpt.injective (ui.symm.trans vj)))
    · exact (Finset.disjoint_left.mp (hdiff i j hij))
        (Finset.mem_sdiff.mpr ⟨hi,hz⟩) (Finset.mem_sdiff.mpr ⟨hj,hz⟩)
  · intro v
    simpa only [A,Finset.mem_sdiff,Finset.mem_univ,true_and,kmem] using htv v

end
end DenseVTSpanning
