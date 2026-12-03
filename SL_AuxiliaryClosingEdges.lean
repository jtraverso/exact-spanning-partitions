module

public import SL_RequestConnectorBudget

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

private theorem distinct_representatives_of_large_sets {I X : Type*} [Fintype I] [DecidableEq X]
    (near : I → Finset X) (size : ∀ i, Fintype.card I ≤ (near i).card) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ near i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp
  intro S
  rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  · exact (Finset.card_le_univ S).trans ((size i).trans (Finset.card_le_card
      (fun x hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)))

/-- Select one internal edge for every cycle, all disjoint from one another
and the original terminals. This applies to either kind of one-block host
when the request has no physical connector type. In a paired block each
selected edge has its two ends on opposite fine sides by internality. -/
theorem request_auxiliary_closing_edges {n t L extra : ℕ} {α ε : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hP : Admissible α G P) (hR : Compatible G F L R) (hb : Budget ε P G F J extra)
    (ha : 0 < α) (ha1 : α ≤ 1) (hε : ε ≤ α^3/10000000) (hL : 10000000/α^6 ≤ (L:ℝ)) :
    ∃ out : ({i : Fin t // R.ends i = none} × Bool) ↪ V n,
      (∀ w, out w ∉ F ∪ (Terminals R).toFinset) ∧
      ∀ i, GoodEdge G J F (out (i,false)) (out (i,true)) ∧ Internal P (out (i,false)) (out (i,true)) := by
  classical
  obtain ⟨d,_,hd,hdeg⟩ := hP.2.2.2.2.2.1
  obtain ⟨_,jc,hjc,hcost⟩ := hb
  let jq := ((EdgePairs J).filter (fun e => ¬ Internal P e.1 e.2)).card
  change ((F.card+extra+jc+jq : ℕ):ℝ) ≤ ε*n at hcost
  have hlen : t*L ≤ n := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin t) _ => hR.2.1 i)
    have ht : t*L ≤ ∑ i, R.order i := by simpa [nsmul_eq_mul] using h
    have hg := hR.2.2.1
    omega
  have h3 : α^3 ≤ α := by
    have : α^2 ≤ 1 := pow_le_one₀ ha.le ha1
    nlinarith only [mul_le_mul_of_nonneg_left this ha.le]
  have h6 : α^6 ≤ α := by
    have : α^5 ≤ 1 := pow_le_one₀ ha.le ha1
    nlinarith only [mul_le_mul_of_nonneg_left this ha.le]
  have htn : (t:ℝ)*(L:ℝ) ≤ n := by exact_mod_cast hlen
  have hbase := (div_le_iff₀ (pow_pos ha 6)).mp hL
  have hsmall : (t:ℝ)*10000000 ≤ α*n := by
    nlinarith only [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg t (α := ℝ)),
      mul_le_mul_of_nonneg_right htn (pow_nonneg ha.le 6),
      mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg n (α := ℝ))]
  have hRcost : (F.card:ℝ)+jc+4*t ≤ (d:ℝ) := by
    push_cast at hcost
    nlinarith only [hd,hcost,hsmall,mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n (α := ℝ)),
      mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n (α := ℝ)), Nat.cast_nonneg extra (α := ℝ),
      Nat.cast_nonneg jq (α := ℝ),mul_nonneg ha.le (Nat.cast_nonneg n (α := ℝ))]
  have room : F.card+jc+4*t ≤ d := by exact_mod_cast hRcost
  let fixed := F ∪ (Terminals R).toFinset
  have hfixed : fixed.card ≤ F.card + 2*t :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (request_terminal_count_le R) _)
  obtain ⟨u₀,_⟩ := hP.2.2.1 ⟨0,hP.1⟩
  have hdn : d ≤ n := by
    rw [← hdeg u₀]
    exact (Finset.card_le_univ _).trans (by simp)
  let free := Finset.univ \ fixed
  have hf : t ≤ free.card := by
    have hu : free.card = n-fixed.card := by simp [free,Finset.card_sdiff_of_subset]
    omega
  obtain ⟨u,hu,huFree⟩ := distinct_representatives_of_large_sets (fun _ : Fin t => free)
    (fun _ => by simpa using hf)
  let protectedSet := fixed ∪ Finset.univ.image u
  have hprot : protectedSet.card ≤ fixed.card+t := by
    have hi : (Finset.univ.image u).card ≤ t := Finset.card_image_le.trans (by simp)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hi _)
  let near (i : Fin t) := Finset.univ.filter (fun v =>
    G.Adj (u i) v ∧ Internal P (u i) v ∧ ¬ J.Adj (u i) v ∧ v ∉ protectedSet)
  have size (i : Fin t) : t ≤ (near i).card := by
    let bad := Finset.univ.filter (fun v => J.Adj (u i) v ∧ Internal P (u i) v)
    let core := Finset.univ.filter (fun v => G.Adj (u i) v ∧ Internal P (u i) v)
    have hc : core.card = d := hdeg _
    have hb' : bad.card ≤ jc := hjc _
    have sub : core ⊆ near i ∪ protectedSet ∪ bad := by
      intro v hv
      obtain ⟨ha,hi⟩ := (Finset.mem_filter.mp hv).2
      by_cases hJ : J.Adj (u i) v
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ,hi⟩)
      by_cases hp : v ∈ protectedSet
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,ha,hi,hJ,hp⟩))
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have h' := Finset.card_union_le (near i) protectedSet
    omega
  obtain ⟨v,hv,hvNear⟩ := distinct_representatives_of_large_sets near (fun i => by simpa using size i)
  have hV (i : Fin t) := (Finset.mem_filter.mp (hvNear i)).2
  have hU (i : Fin t) : u i ∉ fixed := (Finset.mem_sdiff.mp (huFree i)).2
  have sep (i j : Fin t) : u i ≠ v j := by
    intro e
    exact (hV j).2.2.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩))
  let pick (w : {i : Fin t // R.ends i = none} × Bool) := if w.2 then v w.1.1 else u w.1.1
  have inj : Function.Injective pick := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    cases b <;> cases c
    · exact Prod.ext (Subtype.ext (hu e)) rfl
    · exact False.elim (sep _ _ e)
    · exact False.elim (sep _ _ e.symm)
    · exact Prod.ext (Subtype.ext (hv e)) rfl
  have hVr (i : Fin t) : v i ∉ fixed := fun h => (hV i).2.2.2 (Finset.mem_union_left _ h)
  refine ⟨⟨pick,inj⟩,?_,?_⟩
  · rintro ⟨i,b⟩
    cases b with
    | false => exact hU i
    | true => exact hVr i
  · intro i
    exact ⟨⟨fun h => hU i (Finset.mem_union_left _ h),fun h => hVr i (Finset.mem_union_left _ h),
      (hV i).1,(hV i).2.2.1⟩,(hV i).2.1⟩

end
end DenseVTSpanning
