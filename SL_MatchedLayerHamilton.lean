module

public import SL_SampledIndexLinkage
public import SL_SpanningListDecode

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- A boundary-free sampled index layer has a directed Hamilton cycle.
A surviving off-diagonal arc closes the prescribed path for one pair. -/
theorem sampled_index_hamilton : ∃ H : ℝ, 0 < H ∧
    ∀ {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U]
      (R : U → U → Prop) (e f : V ↪ U) (x δ : ℝ),
      0 < x → x ≤ 1 → x/2 ≤ δ → δ ≤ x → H ≤ x^6*Fintype.card V →
      TwoSidedRectangle R (Finset.univ.map e) (Finset.univ.map f) (narrowSampleGain x)
        (narrowSampleMass x) (narrowSampleWindow x) →
      (∀ i, neighborCountRange (Finset.univ.map f) (R (e i)) δ 2) →
      (∀ j, neighborCountRange (Finset.univ.map e) (fun u => R u (f j)) δ 2) →
      ∃ (u : V) (C : List V), C.head?=some u ∧ C.Nodup ∧
        (C++[u]).IsChain (fun v w => R (e w) (f v)) ∧ ∀ v, v ∈ C := by
  obtain ⟨T,hT,link⟩ := sampled_index_spanning_linkage
  refine ⟨max T 16,hT.trans_le (le_max_left _ _),?_⟩
  intro V U _ _ _ R e f x δ hx hx1 hlo hhi hsize rect rows cols
  classical
  let m := Fintype.card V
  let D (a b : V) := R (e b) (f a)
  have pay := (le_max_left T 16).trans hsize
  have sixteen : 16 ≤ x^6*(m:ℝ) := (le_max_right T 16).trans hsize
  have hm : 0 < m := by
    by_contra! hn
    have h0 : m=0 := by omega
    rw [h0,Nat.cast_zero,mul_zero] at sixteen
    norm_num at sixteen
  letI : Nonempty V := Fintype.card_pos_iff.mp hm
  let v := Classical.choice (inferInstance : Nonempty V)
  let S := Finset.univ.filter (D v)
  have deg : (m:ℝ)*(δ/2) ≤ (S.card:ℝ) := by
    simpa only [S,D,m,neighborCountRange,Finset.filter_map,Finset.card_map,Finset.card_univ,Function.comp_def]
      using (cols v).1
  have hx5 : x^5 ≤ 1 := by simpa using pow_le_pow_left₀ hx.le hx1 5
  have hx6 : x^6 ≤ x := by nlinarith only [mul_le_mul_of_nonneg_right hx5 hx.le]
  have hmass : 1 < S.card := by
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
    have h : (1:ℝ) < S.card := by
      nlinarith only [deg,sixteen,mul_le_mul_of_nonneg_right hx6 hm0,mul_le_mul_of_nonneg_right hlo hm0]
    exact_mod_cast h
  obtain ⟨u,hu,hne⟩ : ∃ u ∈ S, u ≠ v := by
    by_contra h
    have hs : S ⊆ {v} := by
      intro i hi
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact h ⟨i,hi,hne⟩
    have h' : S.card ≤ 1 := by simpa using Finset.card_le_card hs
    omega
  let ends : Unit × Bool ↪ V := ⟨fun z => if z.2 then v else u,by
    rintro ⟨⟨⟩,p⟩ ⟨⟨⟩,q⟩
    cases p <;> cases q <;> simp [hne,hne.symm]⟩
  obtain ⟨body,paths,part,_⟩ := link R e f ends () x δ hx hx1 hlo hhi pay rect rows cols
    (by simp <;> positivity)
  let C := u :: (body () ++ [v])
  have hn : C.Nodup := (paths ()).2
  have hc : C.IsChain D := (paths ()).1
  have hlast : C.getLast? = some v := by
    change ((u :: body ()) ++ [v]).getLast? = some v
    rw [List.getLast?_append_of_ne_nil _ (by simp)] <;> rfl
  refine ⟨u,C,rfl,hn,hc.append (List.isChain_singleton _) ?_,?_⟩
  · intro a ha b hb
    have ha' : v = a := Option.mem_some_iff.mp (hlast ▸ ha)
    have hb' : u = b := Option.mem_some_iff.mp hb
    exact ha' ▸ hb' ▸ (Finset.mem_filter.mp hu).2
  · intro z
    obtain ⟨j,hj,_⟩ := part z
    cases j
    exact hj

/-- An intact matched layer satisfying the sampled rectangle and semidegree
bounds has a Hamilton cycle in the surviving physical host. -/
theorem physical_matched_layer_hamilton : ∃ H : ℝ, 0 < H ∧
    ∀ {n : ℕ} {I : Type*} [DecidableEq I] (G J : SimpleGraph (V n)) (F : Finset (V n))
      (d : V n → Option (V n)) (e f : I ↪ V n) (W : Finset I) (x δ : ℝ),
      let R := survivingRectangleRelation G.Adj J.Adj d
      Disjoint (W.map e) (W.map f) → (∀ i ∈ W, GoodEdge G J F (e i) (f i)) →
      0 < x → x ≤ 1 → x/2 ≤ δ → δ ≤ x → H ≤ x^6*W.card →
      TwoSidedRectangle R (W.map e) (W.map f) (narrowSampleGain x)
        (narrowSampleMass x) (narrowSampleWindow x) →
      (∀ i ∈ W, neighborCountRange (W.map f) (R (e i)) δ 2) →
      (∀ j ∈ W, neighborCountRange (W.map e) (fun u => R u (f j)) δ 2) →
      ∃ p : Fin (2*W.card) ≃ ↥(W.map e ∪ W.map f),
        (∀ u v : Fin (2*W.card), u.val+1=v.val → GoodEdge G J F (p u).val (p v).val) ∧
        (∀ u v : Fin (2*W.card), u.val+1=2*W.card → v.val=0 → GoodEdge G J F (p u).val (p v).val) := by
  obtain ⟨H,hH,ham⟩ := sampled_index_hamilton
  refine ⟨H,hH,?_⟩
  intro n I _ G J F d e f W x δ R hsep hmatch hx hx1 hlo hhi hsize rect rows cols
  classical
  let ι : ↥W ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have atIndex (u : I ↪ V n) (i : ↥W) : (ι.trans u) i = u i.val := rfl
  have mapped (u : I ↪ V n) : Finset.univ.map (ι.trans u) = W.map u := by
    rw [← Finset.map_map]
    have eq : Finset.univ.map ι = W := by ext j; simp [ι]
    rw [eq]
  obtain ⟨s,C,hh,hn,hclose,hs⟩ := ham R (ι.trans e) (ι.trans f) x δ hx hx1 hlo hhi
    (by simpa only [Fintype.card_coe] using hsize) (by simpa only [mapped] using rect)
    (fun i => by simpa only [mapped,atIndex] using rows i.val i.property)
    (fun j => by simpa only [mapped,atIndex] using cols j.val j.property)
  apply decode_spanning_intact_cycle G J F d e f W hsep hmatch
  refine ⟨s,C,hh,hn,hclose.imp ?_,hs⟩
  intro u v huv
  change 0 < poolArcWeight G J d (e v.val) (f u.val)
  change survivingRectangleRelation G.Adj J.Adj d (e v.val) (f u.val) at huv
  simp [poolArcWeight,huv]

end
end DenseVTSpanning
