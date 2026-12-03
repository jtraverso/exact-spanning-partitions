module

public import SL_LocalSpanningLinkage

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- A prescribed directed path with its two terminals restored. -/
def prescribedPathVertices {I V : Type*} (ends : I × Bool ↪ V) (body : I → List V) (i : I) :
    List V := ends (i,false) :: (body i ++ [ends (i,true)])

/-- Exact sum of the orders of the paths in a covering family. -/
theorem prescribed_path_order_sum {I V : Type*} [Fintype I] [Fintype V]
    (ends : I × Bool ↪ V) (body : I → List V)
    (hn : ∀ i, (prescribedPathVertices ends body i).Nodup)
    (hc : ∀ v, ∃! i, v ∈ prescribedPathVertices ends body i) :
    ∑ i, ((body i).length+2) = Fintype.card V := by
  let P := prescribedPathVertices ends body
  let Z := (i : I) × Fin (P i).length
  let f (z : Z) := (P z.1).get z.2
  have inj : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    change (P i).get s = (P j).get t at eq
    have hi : (P i).get s ∈ P i := List.get_mem _ _
    have hj : (P i).get s ∈ P j := by rw [eq]; exact List.get_mem _ _
    have hij : i=j := (hc _).unique hi hj
    subst j
    have he := (hn i).injective_get eq
    subst t
    rfl
  have surj : Function.Surjective f := by
    intro v
    obtain ⟨i,hv,_⟩ := hc v
    obtain ⟨t,ht⟩ := List.mem_iff_get.mp hv
    exact ⟨⟨i,t⟩,ht⟩
  have count := Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  simpa [Z,P,prescribedPathVertices,Nat.add_assoc] using count

/-- A common path family for every ordered pair, including the distinguished
pair. Every physical vertex belongs to exactly one simple path. -/
theorem uniform_local_spanning_linkage {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] (R : V → V → Prop) (ends : I × Bool ↪ V) (r : I)
    (g β τ γ a : ℝ) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (htg : 4096*τ ≤ γ) (hga : γ ≤ a) (ha : a ≤ 1)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g β τ)
    (hout : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (hmax : ∀ v, ((Finset.univ.filter (R v)).card:ℝ) ≤ a*Fintype.card V)
    (hcount : ((Fintype.card I-1 : ℕ):ℝ) ≤ g^2*Fintype.card V/128)
    (hscale : 256*1000000000*(a/β+Real.log (2/(γ*β*g))) ≤ γ^2*g^3*Fintype.card V) :
    ∃ body : I → List V,
      (∀ i, (prescribedPathVertices ends body i).IsChain R ∧ (prescribedPathVertices ends body i).Nodup) ∧
      (∀ v, ∃! i, v ∈ prescribedPathVertices ends body i) ∧
      ∀ i, i ≠ r → (body i).length = 4*hamiltonLadderIndex g := by
  classical
  let J := {i : I // i ≠ r}
  let e : J × Bool ↪ I × Bool := (Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)
  let E := e.trans ends
  have exclude (z : J × Bool) (s : Bool) : E z ≠ ends (r,s) := by
    intro he
    exact z.1.property (congrArg Prod.fst (ends.injective he))
  have hst : ends (r,false) ≠ ends (r,true) := by
    intro he
    exact Bool.false_ne_true (congrArg Prod.snd (ends.injective he))
  have hJ : Fintype.card J = Fintype.card I - 1 := by
    change Fintype.card {i : I // ¬ i = r} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  let h := 4*hamiltonLadderIndex g
  obtain ⟨p,u,hp,hd,hc,hs,cover⟩ := local_spanning_linkage_at_threshold R E
    (ends (r,false)) (ends (r,true)) hst (fun z => exclude z false) (fun z => exclude z true)
    g β τ γ a hb hbg hgt htg hga ha hrect hout hin hmax (by simpa only [hJ] using hcount) hscale
  let mid (t : Fin h) : Fin (h+2) := ⟨t.val+1,by omega⟩
  let short (j : J) := List.ofFn (fun t : Fin h => p j (mid t))
  let body (i : I) := if hi : i=r then u else short ⟨i,hi⟩
  have hroot : prescribedPathVertices ends body r = ends (r,false) :: (u ++ [ends (r,true)]) := by
    simp [prescribedPathVertices,body]
  have hshort (j : J) : prescribedPathVertices ends body j.val = List.ofFn (fun t => p j t) := by
    change ends (j.val,false) :: (body j.val ++ [ends (j.val,true)]) = _
    rw [show body j.val = short j by simp [body,j.property]]
    symm
    calc
      _ = p j 0 :: List.ofFn (fun t : Fin (h+1) => p j t.succ) := List.ofFn_succ
      _ = _ := by
        rw [List.ofFn_succ' (fun t : Fin (h+1) => p j t.succ), List.concat_eq_append]
        exact congrArg₂ (fun x z : V => x :: (short j ++ [z])) (hp j).1 (hp j).2.1
  have memshort (j : J) (v : V) : v ∈ prescribedPathVertices ends body j.val ↔ ∃ t, p j t = v := by
    rw [hshort,List.mem_ofFn]
  have memroot (v : V) : v ∈ prescribedPathVertices ends body r ↔ ¬ ∃ j t, p j t = v := by
    rw [hroot]
    exact cover v
  have unique_short (j l : J) (v : V) (hj : ∃ t, p j t = v) (hl : ∃ t, p l t = v) : j=l := by
    by_contra hne
    obtain ⟨s,hs⟩ := hj
    obtain ⟨t,ht⟩ := hl
    exact Finset.disjoint_left.mp (hd j l hne) (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs⟩)
      (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩)
  refine ⟨body,?_,?_,?_⟩
  · intro i
    by_cases he : i=r
    · subst i
      rw [hroot]
      exact ⟨hc,hs⟩
    · let j : J := ⟨i,he⟩
      rw [hshort j]
      constructor
      · rw [List.isChain_iff_getElem]
        intro n hn
        have hn' : n+1 < h+2 := by simpa using hn
        simpa only [List.getElem_ofFn] using (hp j).2.2 ⟨n,by omega⟩ ⟨n+1,hn'⟩ rfl
      · apply List.pairwise_ofFn.mpr
        intro s t hst he'
        exact (ne_of_lt hst) ((p j).injective he')
  · intro v
    by_cases hw : ∃ j t, p j t = v
    · obtain ⟨j,t,ht⟩ := hw
      refine ⟨j.val,(memshort j v).mpr ⟨t,ht⟩,?_⟩
      intro l hl
      by_cases he : l=r
      · subst l
        exact ((memroot v).mp hl ⟨j,t,ht⟩).elim
      · exact congrArg Subtype.val (unique_short ⟨l,he⟩ j v ((memshort ⟨l,he⟩ v).mp hl) ⟨t,ht⟩)
    · refine ⟨r,(memroot v).mpr hw,?_⟩
      intro l hl
      by_contra he
      exact hw ⟨⟨l,he⟩,(memshort ⟨l,he⟩ v).mp hl⟩
  · intro i he
    simp [body,he,short,h]

end
end DenseVTSpanning
