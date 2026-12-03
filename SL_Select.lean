module

public import SL_F03Statements

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators Classical

noncomputable section

private theorem internal_reverse {n : ℕ} {P : Partition n} {u v : V n}
    (h : Internal P u v) : Internal P v u :=
  ⟨h.1.symm, fun hp => Ne.symm (h.2 hp)⟩

/-- At a fixed vertex, every incident noninternal fault determines a distinct
increasing pair in the global edge-fault budget. -/
private theorem fault_degree_le {n jc : ℕ} (P : Partition n) (J : SimpleGraph (V n))
    (hcore : ∀ u, (Finset.univ.filter (fun v => J.Adj u v ∧ Internal P u v)).card ≤ jc)
    (u : V n) :
    J.degree u ≤ jc + ((EdgePairs J).filter (fun e => ¬ Internal P e.1 e.2)).card := by
  classical
  let core := Finset.univ.filter (fun v => J.Adj u v ∧ Internal P u v)
  let outside := Finset.univ.filter (fun v => J.Adj u v ∧ ¬ Internal P u v)
  let bad := (EdgePairs J).filter (fun e => ¬ Internal P e.1 e.2)
  let rep : V n → V n × V n := fun v => if u < v then (u,v) else (v,u)
  have hrep : Function.Injective rep := by
    intro v w heq
    by_cases hv : u < v <;> by_cases hw : u < w <;>
      simp [rep, hv, hw] at heq <;> aesop
  have himage : outside.image rep ⊆ bad := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hadj,hn⟩ := (Finset.mem_filter.mp hv).2
    by_cases hlt : u < v
    · simp [bad, rep, EdgePairs, hlt, hadj, hn]
    · have hvu : v ≠ u := by
        rintro rfl
        exact J.irrefl hadj
      have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) hvu
      have hn' : ¬ Internal P v u := fun q => hn (internal_reverse q)
      simp [bad, rep, EdgePairs, hlt, hgt, hadj.symm, hn']
  have ho : outside.card ≤ bad.card := by
    calc
      _ = (outside.image rep).card := (Finset.card_image_of_injective outside hrep).symm
      _ ≤ _ := Finset.card_le_card himage
  have hcover : J.neighborFinset u ⊆ core ∪ outside := by
    intro v hv
    have ha : J.Adj u v := by simpa using hv
    by_cases hi : Internal P u v <;> simp [core, outside, hi, ha]
  have htotal := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcor : core.card ≤ jc := hcore u
  change J.degree u ≤ jc + bad.card
  have hdeg : (J.neighborFinset u).card = J.degree u := by simp
  omega

/-- Choose distinct surviving auxiliary vertices for all target-edge incidences.
The noninternal part of the fault budget counts each unordered host edge once. -/
theorem selectSubdivisionNeighbors {n h : ℕ} {α ε : ℝ}
    {P : Partition n} {G J : SimpleGraph (V n)} {H : SimpleGraph (V h)}
    {F : Finset (V n)} {root : V h → V n}
    (hhost : Host α G) (hbudget : Budget ε P G F J h)
    (hsurv : ∀ u, root u ∉ F)
    (hroom : ε * (n : ℝ) + 2 * ((EdgePairs H).card : ℝ) ≤ α * (n : ℝ)) :
    ∃ left right : EdgeIndex H → V n,
      Function.Injective (fun z : EdgeIndex H × Bool => if z.2 then right z.1 else left z.1) ∧
      (∀ e, left e ∉ F ∪ Finset.univ.image root ∧ right e ∉ F ∪ Finset.univ.image root) ∧
      (∀ e, GoodEdge G J F (root e.val.1) (left e)) ∧
      (∀ e, GoodEdge G J F (right e) (root e.val.2)) := by
  classical
  obtain ⟨_,jc,hjc,hcost⟩ := hbudget
  let bad := (EdgePairs J).filter (fun e => ¬ Internal P e.1 e.2)
  let forbidden := F ∪ Finset.univ.image root
  let source : EdgeIndex H × Bool → V h := fun z =>
    if z.2 then z.1.val.2 else z.1.val.1
  let near : (EdgeIndex H × Bool) → Finset (V n) := fun z =>
    Finset.univ.filter (fun v => G.Adj (root (source z)) v ∧
      ¬ J.Adj (root (source z)) v ∧ v ∉ forbidden)
  have hforbid : forbidden.card ≤ F.card + h := by
    have hi : (Finset.univ.image root).card ≤ h := by
      calc
        _ ≤ (Finset.univ : Finset (V h)).card := Finset.card_image_le
        _ = h := by simp
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hi _)
  have hc : ((F.card + h + jc + bad.card : ℕ) : ℝ) ≤ ε * (n : ℝ) := hcost
  have hsize (z : EdgeIndex H × Bool) : 2 * (EdgePairs H).card ≤ (near z).card := by
    let u := root (source z)
    have cap : F.card + h + jc + bad.card + 2 * (EdgePairs H).card ≤ G.degree u := by
      have hh := hroom.trans (hhost.2.2 u)
      exact_mod_cast (add_le_add hc (le_refl (2 * ((EdgePairs H).card : ℝ)))).trans hh
    have hj : J.degree u ≤ jc + bad.card := fault_degree_le P J hjc u
    have hcover : G.neighborFinset u ⊆ near z ∪ forbidden ∪ J.neighborFinset u := by
      intro v hv
      have hg : G.Adj u v := by simpa using hv
      by_cases hF : v ∈ forbidden
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hF)
      by_cases hJ : J.Adj u v
      · exact Finset.mem_union_right _ (by simpa using hJ)
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, hJ, hF⟩))
    have htotal := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hun := Finset.card_union_le (near z) forbidden
    have hdG : (G.neighborFinset u).card = G.degree u := by simp
    have hdJ : (J.neighborFinset u).card = J.degree u := by simp
    omega
  have hall : ∀ s : Finset (EdgeIndex H × Bool), s.card ≤ (s.biUnion near).card := by
    intro s
    rcases s.eq_empty_or_nonempty with h | ⟨z,hz⟩
    · simp [h]
    · have hi : s.card ≤ 2 * (EdgePairs H).card := by
        simpa [EdgeIndex, Nat.mul_comm] using Finset.card_le_univ s
      have hsub : near z ⊆ s.biUnion near := by
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨z,hz,hv⟩
      exact hi.trans ((hsize z).trans (Finset.card_le_card hsub))
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  have info (z : EdgeIndex H × Bool) :
      G.Adj (root (source z)) (f z) ∧ ¬ J.Adj (root (source z)) (f z) ∧ f z ∉ forbidden :=
    (Finset.mem_filter.mp (hmem z)).2
  refine ⟨fun e => f (e,false), fun e => f (e,true), ?_, ?_, ?_, ?_⟩
  · rintro ⟨e,b⟩ ⟨d,c⟩ heq
    apply hf
    cases b <;> cases c <;> simpa using heq
  · exact fun e => ⟨(info (e,false)).2.2, (info (e,true)).2.2⟩
  · intro e
    obtain ⟨hg,hj,havoid⟩ := info (e,false)
    exact ⟨hsurv _, fun hv => havoid (Finset.mem_union_left _ hv), hg, hj⟩
  · intro e
    obtain ⟨hg,hj,havoid⟩ := info (e,true)
    exact ⟨fun hv => havoid (Finset.mem_union_left _ hv), hsurv _, hg.symm,
      fun ha => hj ha.symm⟩

end

end DenseVTSpanning
