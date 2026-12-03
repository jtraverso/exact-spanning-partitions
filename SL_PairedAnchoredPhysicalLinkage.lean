module

public import SL_AnchoredSampleLinkage
public import SL_ProtectedPairTerminals
public import SL_PairedPathPartition
public import SL_MatchedSheetConstruction

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

private theorem physical_preimage {U I : Type*} [Fintype I] [DecidableEq U]
    (e : I ↪ U) (S : Finset U) (sub : S ⊆ Finset.univ.map e) :
    (Finset.univ.filter (fun u : I => e u ∈ S)).map e = S := by
  ext u
  constructor
  · intro hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
    exact (Finset.mem_filter.mp hv).2
  · intro hu
    obtain ⟨v,_,eq⟩ := Finset.mem_map.mp (sub hu)
    exact Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hu⟩,eq⟩

/-- Select a fresh perfect matching on both enlarged sheets, excluding all
terminal-to-terminal edges. The matched indices of all prescribed ends are distinct. -/
theorem paired_anchor_terminal_matching {U I : Type*} [DecidableEq U] [Fintype I]
    (R : U → U → Prop) (A B S T : Finset U) (s : I ↪ ↥A) (t : I ↪ ↥B) (r : I)
    (x δ : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (hlo : x/2 ≤ δ)
    (hS : S ⊆ A) (hT : T ⊆ B) (bal : A.card = B.card)
    (size : (A.card:ℝ) ≤ (1+narrowSampleGain x/8)*S.card)
    (rect : TwoSidedRectangle R S T (narrowSampleGain x) (narrowSampleMass x) (narrowSampleWindow x))
    (rows : ∀ u ∈ A, neighborCountRange T (R u) δ 2)
    (cols : ∀ v ∈ B, neighborCountRange S (fun u => R u v) δ 2)
    (count : (Fintype.card I:ℝ) ≤ (narrowSampleGain x/2)^2*A.card/128) :
    ∃ (μ : ↥A ≃ ↥B) (ends : I × Bool ↪ ↥A),
      (∀ u, R u.val (μ u).val) ∧ ∀ j, ends (j,false) = s j ∧ μ (ends (j,true)) = t j := by
  classical
  have small : (A.card:ℝ) ≤ 2*S.card := by
    have hg : narrowSampleGain x ≤ 1 := by dsimp [narrowSampleGain]; linarith only [hx1]
    nlinarith only [size,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg S.card),Nat.cast_nonneg S.card (α:=ℝ)]
  have big := rectangle_adjoin_anchors R S A T B hS hT bal _ _ _
    (by dsimp [narrowSampleWindow]; positivity) (by dsimp [narrowSampleWindow]; linarith only [hx1])
    (by dsimp [narrowSampleGain]; positivity)
    (by dsimp [narrowSampleGain,narrowSampleWindow]; linarith only [hx.le])
    (by dsimp [narrowSampleMass]; positivity) size rect
  let e := sheetInclusion A
  let f := sheetInclusion B
  have hA : Finset.univ.map e = A := (matching_projections_cover (Equiv.refl ↥A)).1
  have hB : Finset.univ.map f = B := (matching_projections_cover (Equiv.refl ↥B)).1
  have lifted := rectangle_pullback R e f Finset.univ Finset.univ _ _ _
    (show TwoSidedRectangle R (Finset.univ.map e) (Finset.univ.map f) _ _ _ by
      rw [hA,hB]; exact big)
  have lower {X : Finset U} (hX : X.card = S.card) {Y : Finset U} (hXY : X ⊆ Y)
      (pred : U → Prop) (deg : neighborCountRange X pred δ 2) :
      x/8*A.card ≤ ((Y.filter pred).card:ℝ) := by
    have low := deg.1
    rw [hX] at low
    have incl : X.filter pred ⊆ Y.filter pred := Finset.filter_subset_filter _ hXY
    nlinarith only [low,(Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card incl),
      mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg S.card),mul_le_mul_of_nonneg_left small hx.le]
  have row (u : ↥A) : x/8*(Fintype.card ↥A:ℝ) ≤ ((Finset.univ.filter (fun v : ↥B => R (e u) (f v))).card:ℝ) := by
    have h := lower rect.1.symm hT (R (e u)) (rows _ u.property)
    rw [← hB] at h
    simpa [Finset.filter_map,Function.comp_def] using h
  have col (v : ↥B) : x/8*(Fintype.card ↥A:ℝ) ≤ ((Finset.univ.filter (fun u : ↥A => R (e u) (f v))).card:ℝ) := by
    have h := lower rfl hS (fun u => R u (f v)) (cols _ v.property)
    conv at h => rhs; rw [← hA]
    simpa [Finset.filter_map,Function.comp_def] using h
  have xx : x^2 ≤ x := by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  have gc : (narrowSampleGain x/2)^2 ≤ narrowSampleMass x/2 := by
    dsimp [narrowSampleGain,narrowSampleMass]
    nlinarith only [sq_nonneg x]
  obtain ⟨μ,ends,hμ,_,he⟩ := opposite_pair_terminal_matching (fun u v => R (e u) (f v)) s t r
    (narrowSampleGain x/2) (narrowSampleMass x/2) (2*narrowSampleWindow x) (x/8)
    (by dsimp [narrowSampleMass]; positivity)
    (by dsimp [narrowSampleMass,narrowSampleGain]; nlinarith only [xx,hx.le])
    (by dsimp [narrowSampleGain,narrowSampleWindow]; linarith only [hx.le])
    (by dsimp [narrowSampleWindow]; linarith only [hx.le]) lifted row col
    (by simpa only [min_eq_left gc,Fintype.card_coe] using count)
  exact ⟨μ,ends,hμ,he⟩

/-- Starting only from physical sheets and a free sample, choose the protected
matching, route the matched indices and decode actual disjoint spanning paths.
Each request may independently reverse the orientation of its opposite-side ends. -/
theorem physical_paired_anchored_spanning_linkage : ∃ H : ℝ, 0 < H ∧
    ∀ {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (G J : SimpleGraph (V n))
      (F A B S T : Finset (V n)) (s : I ↪ ↥A) (t : I ↪ ↥B) (r : I)
      (rev : I → Bool) (d : V n → Option (V n)) (x δ : ℝ),
      let R := survivingRectangleRelation G.Adj J.Adj d
      S ⊆ A → T ⊆ B → A.card = B.card → Disjoint A B → Disjoint (A ∪ B) F →
      0 < x → x ≤ 1 → x/2 ≤ δ → δ ≤ x → H ≤ x^6*S.card →
      (A.card:ℝ) ≤ (1+narrowSampleGain x/8)*S.card →
      TwoSidedRectangle R S T (narrowSampleGain x) (narrowSampleMass x) (narrowSampleWindow x) →
      (∀ u ∈ A, neighborCountRange T (R u) δ 2) →
      (∀ v ∈ B, neighborCountRange S (fun u => R u v) δ 2) →
      (Fintype.card I:ℝ) ≤ (narrowSampleGain x/2)^2*A.card/128 →
      ∃ p : I → List (V n), (∀ j, (p j).IsChain (GoodEdge G J F) ∧ (p j).Nodup ∧
        (p j).head? = some (if rev j then (t j).val else (s j).val) ∧
        (p j).getLast? = some (if rev j then (s j).val else (t j).val)) ∧
        (∀ j v, v ∈ p j → v ∈ A ∪ B) ∧ (∀ v ∈ A ∪ B, ∃! j, v ∈ p j) := by
  obtain ⟨H,hH,link⟩ := anchored_sheets_spanning_linkage
  refine ⟨H,hH,?_⟩
  intro n I _ _ G J F A B S T s t r rev d x δ R hS hT bal dis clean hx hx1 hlo hhi scale size rect rows cols count
  classical
  obtain ⟨μ,a,hμ,ha⟩ := paired_anchor_terminal_matching R A B S T s t r x δ hx hx1 hlo
    hS hT bal size rect rows cols count
  let e := sheetInclusion A
  let f := matchedProjection μ
  let W := (Finset.univ : Finset ↥A)
  let ι : ↥W ↪ ↥A := ⟨Subtype.val,Subtype.val_injective⟩
  let lift : ↥A ↪ ↥W := ⟨fun u => ⟨u,Finset.mem_univ _⟩,fun _ _ h => congrArg Subtype.val h⟩
  let ends := a.trans lift
  have whole (g : ↥A ↪ V n) : Finset.univ.map (ι.trans g) = W.map g := by
    rw [← Finset.map_map]
    have t : Finset.univ.map ι = W := by
      ext u
      exact ⟨fun _ => Finset.mem_univ _,fun h => Finset.mem_map.mpr ⟨⟨u,h⟩,Finset.mem_univ _,rfl⟩⟩
    rw [t]
  obtain ⟨hA,hB⟩ := matching_projections_cover μ
  change W.map e = A at hA
  change W.map f = B at hB
  let U := Finset.univ.filter (fun u : ↥W => (ι.trans e) u ∈ S)
  let V' := Finset.univ.filter (fun u : ↥W => (ι.trans f) u ∈ T)
  have us : U.map (ι.trans e) = S := physical_preimage _ _ (by rw [whole,hA]; exact hS)
  have vt : V'.map (ι.trans f) = T := physical_preimage _ _ (by rw [whole,hB]; exact hT)
  have sc : U.card = S.card := by simpa only [Finset.card_map] using congrArg Finset.card us
  have wc : Fintype.card ↥W = A.card := by simp [W]
  have qle : ((Fintype.card I-1:ℕ):ℝ) ≤ (Fintype.card I:ℝ) := by exact_mod_cast Nat.sub_le _ _
  obtain ⟨body,paths,cover,_⟩ := link R (ι.trans e) (ι.trans f) U V' ends r x δ hx hx1 hlo hhi
    (by simpa only [sc] using scale) (by simpa only [wc,sc] using size)
    (by simpa only [us,vt] using rect) (fun u => by rw [vt]; exact rows _ u.val.property)
    (fun u => by rw [us]; exact cols _ (μ u.val).property) (by rw [wc]; exact qle.trans count)
  have matchEdge (u : ↥A) (_ : u ∈ W) : GoodEdge G J F (e u) (f u) :=
    ⟨Finset.disjoint_left.mp clean (Finset.mem_union_left B u.property),
      Finset.disjoint_left.mp clean (Finset.mem_union_right A (μ u).property),
      (hμ u).1,(hμ u).2.1⟩
  have chain (j : I) : (prescribedPathVertices ends body j).IsChain
      (fun u v => 0 < poolOrientedWeight G J d e f e f true u.val v.val) := (paths j).1.imp (fun {u v} huv => by
    change 0 < poolArcWeight G J d (e v.val) (f u.val)
    change survivingRectangleRelation G.Adj J.Adj d (e v.val) (f u.val) at huv
    simp [poolArcWeight,huv])
  obtain ⟨p,hp,hm,hc⟩ := decode_intact_path_partition G J F d e f W (by rw [hA,hB]; exact dis)
    matchEdge ends body (fun j => ⟨chain j,(paths j).2⟩) cover
  rw [hA,hB] at hm hc
  let q (j : I) := if rev j then (p j).reverse else p j
  have mem (j : I) (u : V n) : u ∈ q j ↔ u ∈ p j := by cases he : rev j <;> simp [q,he]
  refine ⟨q,?_,fun j u hu => hm j u ((mem j u).mp hu),?_⟩
  · intro j
    obtain ⟨hchain,hn,hh,hl,_⟩ := hp j
    change (p j).head? = some (a (j,false)).val at hh
    change (p j).getLast? = some (μ (a (j,true))).val at hl
    rw [(ha j).1] at hh
    rw [(ha j).2] at hl
    cases he : rev j with
    | false => simpa [q,he] using And.intro hchain (And.intro hn (And.intro hh hl))
    | true =>
      have back := List.isChain_reverse.mpr (List.IsChain.imp (fun u v (h : GoodEdge G J F u v) =>
        (show GoodEdge G J F v u from ⟨h.2.1,h.1,h.2.2.1.symm,fun k => h.2.2.2 k.symm⟩)) hchain)
      simpa [q,he,hh,hl] using And.intro back hn
  · intro u hu
    obtain ⟨j,hj,uniq⟩ := hc u hu
    exact ⟨j,(mem j u).mpr hj,fun k hk => uniq k ((mem k u).mp hk)⟩

end
end DenseVTSpanning
