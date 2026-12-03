module

public import SL_OrbitBlocks
public import SL_ExpanderSeed
public import SL_RectangleRestriction

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Positive expansion of an induced seed puts all its vertices in one
component of the orbit hull. Disconnected ambient hosts are allowed. -/
theorem orbit_seed_one_label (G : SimpleGraph X) (U : Finset X) (d : ℝ) (hd : 0 < d)
    (hex : ∀ S ⊆ U, 2*S.card ≤ U.card →
      min (d*S.card/10) ((1/8:ℝ)*d^2/10) ≤ seedMass G S (U \ S))
    (x y : X) (hx : x ∈ U) (hy : y ∈ U) :
    orbitSeedLabel G U x = orbitSeedLabel G U y := by
  classical
  by_contra hne
  let S := U.filter (fun z => orbitSeedLabel G U x = orbitSeedLabel G U z)
  let T := U \ S
  have hSU : S ⊆ U := Finset.filter_subset _ _
  have hpart : S ∪ T = U := Finset.union_sdiff_of_subset hSU
  have hdis : Disjoint S T := Finset.disjoint_left.mpr (fun z hz hT => (Finset.mem_sdiff.mp hT).2 hz)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx,rfl⟩
  have hyT : y ∈ T := Finset.mem_sdiff.mpr ⟨hy, fun h => hne (Finset.mem_filter.mp h).2⟩
  have hempty : ((S.product T).filter (fun z => G.Adj z.1 z.2)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hst, he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hst
    obtain ⟨htU,htS⟩ := Finset.mem_sdiff.mp ht
    have hlabel := (orbitSeedLabel_eq_iff G U z.1 z.2).mpr
      (orbitSeedHull_seed_edge G U (hSU hs) htU he).reachable
    exact htS (Finset.mem_filter.mpr ⟨htU, (Finset.mem_filter.mp hs).2.trans hlabel⟩)
  have h := seed_cut_bipartition G U d hex S T hpart hdis
  rw [seedMass_eq_card, hempty, Finset.card_empty, Nat.cast_zero] at h
  have hpos : 0 < min S.card T.card :=
    lt_min (Finset.card_pos.mpr ⟨x,hxS⟩) (Finset.card_pos.mpr ⟨y,hyT⟩)
  exact (not_lt_of_ge h) (lt_min (by positivity) (by positivity))

/-- Every hull edge belongs to a translate of the entire expanding seed. This
translate stays in its hull component, preserves its minimum degree and
inherits all its cut estimates using actual edges of the sparse hull. -/
theorem orbit_seed_copy (G : SimpleGraph X) (U B : Finset X) (d : ℝ) (hd : 0 < d)
    (hmin : ∀ x ∈ U, d/2 < seedDegree G U x)
    (hex : ∀ S ⊆ U, 2*S.card ≤ U.card →
      min (d*S.card/10) ((1/8:ℝ)*d^2/10) ≤ seedMass G S (U \ S))
    (u v : X) (hB : ∀ z, orbitSeedLabel G U u = orbitSeedLabel G U z → z ∈ B)
    (he : (orbitSeedHull G U).Adj u v) :
    ∃ D : Finset X, D ⊆ B ∧ u ∈ D ∧ v ∈ D ∧
      (∀ x ∈ D, d/2 < ((D.filter ((orbitSeedHull G U).Adj x)).card : ℝ)) ∧
      ∀ S T : Finset X, S ∪ T = D → Disjoint S T →
        min (d * ((min S.card T.card : ℕ) : ℝ) / 10) (d^2/80) ≤
          ((rectangleEdges (orbitSeedHull G U).Adj S T).card : ℝ) := by
  classical
  obtain ⟨_,e,hu,hv⟩ := he
  let K := orbitSeedHull G U
  let j := e.toEquiv.toEmbedding
  let D := U.map e.toEquiv.symm.toEmbedding
  have hmem (z : X) : z ∈ D ↔ e z ∈ U := Finset.mem_map_equiv
  have hsub : D ⊆ B := by
    intro z hz
    apply hB
    apply (orbitSeedLabel_aut G U e u z).mp
    exact orbit_seed_one_label G U d hd hex _ _ hu ((hmem z).mp hz)
  have adj (a b : X) (ha : a ∈ D) (hb : b ∈ D) : K.Adj a b ↔ G.Adj (e a) (e b) :=
    ⟨fun h => e.map_rel_iff.mpr h.1,
      fun h => ⟨e.map_rel_iff.mp h, e, (hmem a).mp ha, (hmem b).mp hb⟩⟩
  refine ⟨D, hsub, (hmem u).mpr hu, (hmem v).mpr hv, ?_, ?_⟩
  · intro x hx
    have hcard : (D.filter (K.Adj x)).card = (U.filter (G.Adj (e x))).card := by
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyD,hyE⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨(hmem y).mp hyD, (adj x y hx hyD).mp hyE⟩
      · intro a _ b _ heq
        exact e.injective heq
      · intro z hz
        obtain ⟨hzU,hxz⟩ := Finset.mem_filter.mp hz
        have hyD : e.symm z ∈ D := (hmem _).mpr (by simpa using hzU)
        exact ⟨e.symm z, Finset.mem_filter.mpr ⟨hyD,(adj _ _ hx hyD).mpr (by simpa using hxz)⟩,
          e.apply_symm_apply z⟩
    change d/2 < ((D.filter (K.Adj x)).card : ℝ)
    rw [hcard, ← seedDegree_eq_card]
    exact hmin (e x) ((hmem _).mp hx)
  · intro S T hp hdis
    have hDU : D.map j = U := by
      ext z
      change z ∈ D.map e.toEquiv.toEmbedding ↔ z ∈ U
      rw [Finset.mem_map_equiv, hmem]
      exact iff_of_eq (congrArg (fun t => t ∈ U) (e.apply_symm_apply z))
    have hp' : S.map j ∪ T.map j = U := by rw [← Finset.map_union,hp,hDU]
    have hSD : S ⊆ D := hp ▸ Finset.subset_union_left
    have hTD : T ⊆ D := hp ▸ Finset.subset_union_right
    have h := seed_cut_bipartition G U d hex (S.map j) (T.map j) hp'
      ((Finset.disjoint_map j).mpr hdis)
    have hcard : (rectangleEdges K.Adj S T).card =
        (((S.map j).product (T.map j)).filter (fun z => G.Adj z.1 z.2)).card := by
      refine Finset.card_bij (fun z _ => (e z.1, e z.2)) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hpair, hed⟩ := Finset.mem_filter.mp hz
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hpair
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_map.mpr ⟨_,ha,rfl⟩,Finset.mem_map.mpr ⟨_,hb,rfl⟩⟩,
          (adj _ _ (hSD ha) (hTD hb)).mp hed⟩
      · intro z _ w _ hzw
        exact Prod.ext (e.injective (congrArg Prod.fst hzw)) (e.injective (congrArg Prod.snd hzw))
      · intro z hz
        obtain ⟨hpair, hed⟩ := Finset.mem_filter.mp hz
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hpair
        obtain ⟨x,hx,hex'⟩ := Finset.mem_map.mp ha
        obtain ⟨y,hy,hey⟩ := Finset.mem_map.mp hb
        change e x = z.1 at hex'
        change e y = z.2 at hey
        exact ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,
          (adj _ _ (hSD hx) (hTD hy)).mpr (by simpa only [hex',hey] using hed)⟩,
          Prod.ext hex' hey⟩
    rw [seedMass_eq_card, ← hcard] at h
    simpa only [Finset.card_map] using h

end
end DenseVTSpanning
