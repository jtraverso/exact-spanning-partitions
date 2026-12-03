module

public import SL_PhysicalLadders
public import SL_LadderSwitch

@[expose] public section
namespace DenseVTSpanning
open scoped Classical
noncomputable section

def ladderEvenPort {k : ℕ} (j : Fin (k+1)) (side : Bool) : Fin (4*k+2) :=
  if side then ⟨4*k+1-2*j.val,by omega⟩ else ⟨2*j.val,by omega⟩

private theorem evenPort_injective (k : ℕ) :
    Function.Injective (fun z : Fin (k+1) × Bool => ladderEvenPort z.1 z.2) := by
  rintro ⟨i,si⟩ ⟨j,sj⟩ he
  have h := congrArg Fin.val he
  cases si <;> cases sj <;> simp [ladderEvenPort] at h ⊢ <;> omega

private theorem even_ne_odd {k : ℕ} (j : Fin (k+1)) (s : Bool) (l : Fin k) (t : Bool) :
    ladderEvenPort j s ≠ ladderOddPort l t := by
  intro he
  have h := congrArg Fin.val he
  cases s <;> cases t <;> simp [ladderOddPort,ladderEvenPort] at h <;> omega

variable {I V : Type*} [Fintype I] [DecidableEq V]
variable {R : V → V → Prop} {A W T : Finset V} {ends : I × Bool ↪ V} {k h : ℕ}
variable (p : PhysicalLadderFamily R A W T ends k h)

def ladderA (z : I × Fin (k+1)) : V := p.spine z.1 (ladderEvenPort z.2 false)
def ladderB (z : I × Fin (k+1)) : V := p.spine z.1 (ladderEvenPort z.2 true)
def ladderBody (i : I) (j : Fin k) : List V := List.ofFn (fun t => p.path (i,j) t)
def ladderOrd (z : I × Fin (k+1)) : List V := ordinaryLadderBodies (ladderBody p z.1) z.2

theorem ladderA_zero (i : I) : ladderA p (i,0) = ends (i,false) := by
  exact p.spineStart i

theorem ladderB_zero (i : I) : ladderB p (i,0) = ends (i,true) := by
  simpa [ladderB,ladderEvenPort] using p.spineEnd i

private theorem step_forward (i : I) (u v : Fin (4*k+2))
    (hu : u.val%2=0) (he : u.val+1=v.val) : R (p.spine i u) (p.spine i v) := by
  simpa only [ladderSpineStep,if_pos hu] using p.spineStep i u v he

private theorem step_backward (i : I) (u v : Fin (4*k+2))
    (hu : u.val%2≠0) (he : u.val+1=v.val) : R (p.spine i v) (p.spine i u) := by
  simpa only [ladderSpineStep,if_neg hu] using p.spineStep i u v he

private theorem ordinary_ends (i : I) (j : Fin k) :
    R (ladderA p (i,j.castSucc)) (p.path (i,j) 0) ∧
    R (p.path (i,j) ⟨h+1,by omega⟩) (ladderB p (i,j.castSucc)) := by
  rw [p.pathStart,p.pathEnd]
  constructor
  · apply step_forward p <;> simp [ladderEvenPort,ladderOddPort] <;> omega
  · apply step_forward p <;> simp [ladderEvenPort,ladderOddPort] <;> omega

private theorem shifted_ends (i : I) (j : Fin k) :
    R (ladderA p (i,j.succ)) (p.path (i,j) 0) ∧
    R (p.path (i,j) ⟨h+1,by omega⟩) (ladderB p (i,j.succ)) := by
  rw [p.pathStart,p.pathEnd]
  constructor
  · apply step_backward p <;> simp [ladderEvenPort,ladderOddPort] <;> omega
  · apply step_backward p <;> simp [ladderEvenPort,ladderOddPort] <;> omega

private theorem last_ends (i : I) :
    R (ladderA p (i,Fin.last k)) (ladderB p (i,Fin.last k)) := by
  apply step_forward p <;> simp [ladderEvenPort] <;> omega

private theorem wrap_q (i : I) (j : Fin k) (x y : V)
    (hx : R x (p.path (i,j) 0)) (hy : R (p.path (i,j) ⟨h+1,by omega⟩) y) :
    (x :: (ladderBody p i j ++ [y])).IsChain R := by
  have hQ : (ladderBody p i j).IsChain R := by
    rw [ladderBody,List.isChain_iff_getElem]
    intro n hn
    have hn' : n+1 < h+2 := by simpa using hn
    simpa only [List.getElem_ofFn] using p.pathStep (i,j) ⟨n,by omega⟩ ⟨n+1,hn'⟩ rfl
  have hfirst : (ladderBody p i j).head? = some (p.path (i,j) 0) := by simp [ladderBody,List.ofFn_succ]
  have hlast : (ladderBody p i j).getLast? = some (p.path (i,j) ⟨h+1,by omega⟩) := by
    rw [ladderBody,List.ofFn_succ' (fun t : Fin (h+2) => p.path (i,j) t),
      List.concat_eq_append,List.getLast?_append] <;> rfl
  have hbody : ((ladderBody p i j) ++ [y]).IsChain R :=
    hQ.append (List.isChain_singleton y) (by simpa [hlast] using hy)
  apply List.IsChain.cons hbody
  have hn : ladderBody p i j ≠ [] := by intro e; rw [e] at hfirst; contradiction
  rw [List.head?_append_of_ne_nil _ hn, hfirst]
  simpa using hx

theorem physical_ladder_shifted_chain (i : I) (j : Fin k) :
    (ladderA p (i,j.succ) :: (ladderBody p i j ++ [ladderB p (i,j.succ)])).IsChain R :=
  wrap_q p i j _ _ (shifted_ends p i j).1 (shifted_ends p i j).2

private theorem ordinary_chain (z : I × Fin (k+1)) :
    (rungVertices (ladderA p) (ladderB p) (ladderOrd p) z).IsChain R := by
  obtain ⟨i,j⟩ := z
  refine Fin.lastCases ?_ (fun t => ?_) j
  · simpa [rungVertices,ladderOrd,ordinaryLadderBodies] using last_ends p i
  · simpa [rungVertices,ladderOrd,ordinaryLadderBodies] using
      wrap_q p i t _ _ (ordinary_ends p i t).1 (ordinary_ends p i t).2

private abbrev Tag (I : Type*) (k h : ℕ) :=
  ((I × Fin (k+1)) × Bool) ⊕ ((I × Fin k) × Fin (h+2))

private def tagValue : Tag I k h → V
  | .inl (z,s) => p.spine z.1 (ladderEvenPort z.2 s)
  | .inr (z,t) => p.path z t

private theorem even_ne_path (i : I) (j : Fin (k+1)) (s : Bool) (z : I × Fin k) (t : Fin (h+2)) :
    p.spine i (ladderEvenPort j s) ≠ p.path z t := by
  intro he
  by_cases ht : t.val = 0
  · have et : t = 0 := Fin.ext ht
    rw [et,p.pathStart] at he
    exact even_ne_odd j s z.2 false (congrArg Prod.snd (p.spineInjective (a₁ := (i,ladderEvenPort j s))
      (a₂ := (z.1,ladderOddPort z.2 false)) he))
  by_cases hz : t.val = h+1
  · have et : t = ⟨h+1,by omega⟩ := Fin.ext hz
    rw [et,p.pathEnd] at he
    exact even_ne_odd j s z.2 true (congrArg Prod.snd (p.spineInjective (a₁ := (i,ladderEvenPort j s))
      (a₂ := (z.1,ladderOddPort z.2 true)) he))
  apply p.pathInteriors z t (by omega) (by omega)
  rw [← he]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩)

private theorem value_injective : Function.Injective (tagValue p) := by
  rintro (⟨⟨i,j⟩,s⟩|⟨z,t⟩) (⟨⟨l,q⟩,r⟩|⟨w,u⟩) he
  · have hz := @p.spineInjective (i,ladderEvenPort j s) (l,ladderEvenPort q r) he
    have hjs := evenPort_injective k (a₁ := (j,s)) (a₂ := (q,r)) (congrArg Prod.snd hz)
    have hi : i=l := congrArg (fun x : I × Fin (4*k+2) => x.1) hz
    have hj : j=q := congrArg (fun x : Fin (k+1) × Bool => x.1) hjs
    have hs : s=r := congrArg (fun x : Fin (k+1) × Bool => x.2) hjs
    exact congrArg Sum.inl (Prod.ext (Prod.ext hi hj) hs)
  · exact (even_ne_path p i j s w u he).elim
  · exact (even_ne_path p l q r z t he.symm).elim
  · exact congrArg Sum.inr (@p.pathInjective (z,t) (w,u) he)

private def owner : Tag I k h → I × Fin (k+1)
  | .inl (z,_) => z
  | .inr ((i,j),_) => (i,j.castSucc)

private def pathTags (i : I) (j : Fin k) : List (Tag I k h) :=
  List.ofFn fun t : Fin (h+2) => .inr ((i,j),t)
private def rungTags (z : I × Fin (k+1)) : List (Tag I k h) :=
  (Sum.inl (z,false) :: ordinaryLadderBodies (pathTags (h := h) z.1) z.2) ++ [Sum.inl (z,true)]

private theorem tags_map (z : I × Fin (k+1)) :
    (rungTags (h := h) z).map (tagValue p) = rungVertices (ladderA p) (ladderB p) (ladderOrd p) z := by
  obtain ⟨i,j⟩ := z
  refine Fin.lastCases ?_ (fun t => ?_) j <;>
    simp [rungTags,ordinaryLadderBodies,ladderOrd,rungVertices,ladderA,ladderB,ladderBody,
      pathTags,tagValue,List.map_ofFn,Function.comp_def]

private theorem tags_nodup (z : I × Fin (k+1)) : (rungTags (h := h) z).Nodup := by
  obtain ⟨i,j⟩ := z
  refine Fin.lastCases ?_ (fun t => ?_) j
  · simp [rungTags,ordinaryLadderBodies]
  · have hn : (pathTags (h := h) i t).Nodup := by
      apply List.pairwise_ofFn.mpr
      intro x y hxy he
      injection he with he
      exact (ne_of_lt hxy) (congrArg Prod.snd he)
    have no (s : Bool) : Sum.inl ((i,t.castSucc),s) ∉ pathTags (h := h) i t := by
      intro hv
      obtain ⟨u,he⟩ := List.mem_ofFn.mp hv
      cases he
    have hh := List.nodup_cons.mpr ⟨no false,hn⟩
    simp only [rungTags,ordinaryLadderBodies,Fin.lastCases_castSucc]
    apply hh.append (List.nodup_singleton _) (List.disjoint_left.mpr ?_)
    intro v hv hw
    have hv' := List.mem_singleton.mp hw
    subst v
    rcases List.mem_cons.mp hv with he|hmem
    · cases he
    · exact no true hmem

private theorem tag_owner (z : I × Fin (k+1)) (t : Tag I k h) (ht : t ∈ rungTags z) : owner t = z := by
  obtain ⟨i,j⟩ := z
  revert ht
  refine Fin.lastCases ?_ (fun q => ?_) j
  · simp [rungTags,ordinaryLadderBodies]
    rintro (rfl|rfl) <;> rfl
  · intro hv
    simp only [rungTags,ordinaryLadderBodies,Fin.lastCases_castSucc] at hv
    rcases List.mem_append.mp hv with hl|hr
    · rcases List.mem_cons.mp hl with e|hp
      · subst t
        rfl
      · obtain ⟨u,he⟩ := List.mem_ofFn.mp hp
        cases he
        rfl
    · have e := List.mem_singleton.mp hr
      subst t
      rfl

/-- The ordinary paths partition disjoint physical rung lists in the host.
Their vertex support lies in the already charged spine and odd-path union. -/
theorem physical_ladder_rung_data :
    (∀ z, (rungVertices (ladderA p) (ladderB p) (ladderOrd p) z).IsChain R) ∧
    (∀ z, (rungVertices (ladderA p) (ladderB p) (ladderOrd p) z).Nodup) ∧
    (∀ z w, z ≠ w → List.Disjoint
      (rungVertices (ladderA p) (ladderB p) (ladderOrd p) z)
      (rungVertices (ladderA p) (ladderB p) (ladderOrd p) w)) ∧
    ∀ z v, v ∈ rungVertices (ladderA p) (ladderB p) (ladderOrd p) z →
      v ∈ routeVertices p.spine ∪ routeVertices p.path := by
  refine ⟨ordinary_chain p,?_,?_,?_⟩
  · intro z
    rw [← tags_map p z]
    exact (tags_nodup z).map (value_injective p)
  · intro z w hz
    rw [← tags_map p z,← tags_map p w]
    apply List.disjoint_left.mpr
    intro v hv hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hw
    have hh := value_injective p he
    exact hz ((tag_owner z a ha).symm.trans (hh ▸ tag_owner w b hb))
  · intro z v hv
    rw [← tags_map p z] at hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    cases t with
    | inl v =>
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v.1.1,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩)
    | inr v =>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v.1,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩)

end
end DenseVTSpanning
