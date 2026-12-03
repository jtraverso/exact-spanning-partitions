module

public import SL_PhysicalSheets

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section
variable {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]

/-- Keep an index exactly when both of its physical endpoints are available. -/
def freePairPool (e f : I ↪ W) (D : Finset W) : Finset I :=
  Finset.univ.filter (fun i => e i ∉ D ∧ f i ∉ D)

def restrictedPoolEmbedding (e : I ↪ W) (S : Finset I) : ↥S ↪ W where
  toFun i := e i.val
  inj' := fun _ _ h => Subtype.ext (e.injective h)

theorem freePairPool_endpoints (e f : I ↪ W) (D : Finset W) (i : I) :
    i ∈ freePairPool e f D ↔ e i ∉ D ∧ f i ∉ D := by simp [freePairPool]

theorem restrictedPool_image (e : I ↪ W) (S : Finset I) :
    Finset.univ.map (restrictedPoolEmbedding e S) = S.map e := by
  ext w
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨i.val,i.property,hi⟩
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,he⟩

/-- Every unavailable vertex eliminates at most one index per projection.
No disjointness of the paired sides is needed. -/
theorem freePairPool_loss (e f : I ↪ W) (D : Finset W) :
    Fintype.card I ≤ (freePairPool e f D).card + 2*D.card := by
  let S := freePairPool e f D
  let hit (a : I ↪ W) := Finset.univ.filter (fun i => a i ∈ D)
  have hcount (a : I ↪ W) : (hit a).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn a
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · exact fun _ _ _ _ h => a.injective h
  have hsub : Finset.univ \ S ⊆ hit e ∪ hit f := by
    intro i hi
    by_cases he : e i ∈ D
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    · by_cases hf : f i ∈ D
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
      · exact ((Finset.mem_sdiff.mp hi).2 ((freePairPool_endpoints e f D i).mpr ⟨he,hf⟩)).elim
  have hU := (Finset.card_le_card hsub).trans (Finset.card_union_le (hit e) (hit f))
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ] at h
  have he := hcount e
  have hf := hcount f
  change Fintype.card I ≤ S.card + 2*D.card
  omega

/-- Faults and reserved anchors are removed together, including both mates
of each removed pair. A strict margin also supplies the nonempty population
needed by the sampling lemma. -/
theorem freePairPool_survives (e f : I ↪ W) (F anchors : Finset W)
    (h : 2*(F.card + anchors.card) < Fintype.card I) :
    (freePairPool e f (F ∪ anchors)).Nonempty ∧
    ∀ i ∈ freePairPool e f (F ∪ anchors),
      e i ∉ F ∧ f i ∉ F ∧ e i ∉ anchors ∧ f i ∉ anchors := by
  have hl := freePairPool_loss e f (F ∪ anchors)
  have hu := Finset.card_union_le F anchors
  refine ⟨Finset.card_pos.mp (by omega),?_⟩
  intro i hi
  obtain ⟨he,hf⟩ := (freePairPool_endpoints _ _ _ _).mp hi
  exact ⟨fun h => he (Finset.mem_union_left _ h),fun h => hf (Finset.mem_union_left _ h),
    fun h => he (Finset.mem_union_right _ h),fun h => hf (Finset.mem_union_right _ h)⟩

/-- Hit the actual matching indices by the union of the two vertex-deletion
sets. The rectangle retention bound and both opposite-side degree budgets
follow from the one numerical bound on the number of removed indices. -/
theorem matched_sheet_pool_geometry {n : ℕ} (P : Partition n) (x : V n × Bool)
    (e f : I ↪ V n) (F anchors : Finset (V n)) (g c : ℝ) (k : ℕ)
    (he : Finset.univ.map e = physicalSheet P x false)
    (hf : Finset.univ.map f = physicalSheet P x true)
    (hkeep : 2*((F.card : ℝ)+anchors.card) ≤ (g/4)*(Fintype.card I : ℝ))
    (hroom : 2*(2*((F.card : ℝ)+anchors.card)+c+1) ≤ k) :
    let S := freePairPool e f (F ∪ anchors)
    let e' := restrictedPoolEmbedding e S
    let f' := restrictedPoolEmbedding f S
    Finset.univ.map e' ⊆ physicalSheet P x false ∧
    Finset.univ.map f' ⊆ physicalSheet P x true ∧
    (1-g/4)*((physicalSheet P x false).card : ℝ) ≤ (Fintype.card ↥S : ℝ) ∧
    (∀ u ∈ physicalSheet P x false, physicalPoolRoom P u f' c k) ∧
    (∀ u ∈ physicalSheet P x true, physicalPoolRoom P u e' c k) := by
  let S := freePairPool e f (F ∪ anchors)
  have hel : Finset.univ.map (restrictedPoolEmbedding e S) ⊆ physicalSheet P x false := by
    rw [restrictedPool_image,← he]
    exact Finset.map_subset_map.mpr (Finset.subset_univ S)
  have hfr : Finset.univ.map (restrictedPoolEmbedding f S) ⊆ physicalSheet P x true := by
    rw [restrictedPool_image,← hf]
    exact Finset.map_subset_map.mpr (Finset.subset_univ S)
  have hma : (physicalSheet P x false).card = Fintype.card I := by rw [← he]; simp
  have hmb : (physicalSheet P x true).card = Fintype.card I := by rw [← hf]; simp
  have hs : Fintype.card ↥S = S.card := Fintype.card_coe _
  have hsle : S.card ≤ Fintype.card I := Finset.card_le_univ _
  have h1 := freePairPool_loss e f (F ∪ anchors)
  change Fintype.card I ≤ S.card + 2*(F ∪ anchors).card at h1
  have h2 := Finset.card_union_le F anchors
  have loss : Fintype.card I - S.card ≤ 2*(F.card+anchors.card) := by omega
  have lreal : ((Fintype.card I - S.card : ℕ) : ℝ) ≤ 2*((F.card : ℝ)+anchors.card) := by
    exact_mod_cast loss
  have keep' := lreal.trans hkeep
  rw [Nat.cast_sub hsle] at keep'
  refine ⟨hel,hfr,?_,?_,?_⟩
  · change (1-g/4)*((physicalSheet P x false).card : ℝ) ≤ (Fintype.card ↥S : ℝ)
    rw [hma,hs]
    linarith only [keep']
  · apply physical_sheet_room P x false _ c k hfr
    change 2*((((physicalSheet P x true).card - Fintype.card ↥S : ℕ) : ℝ)+c+1) ≤ k
    rw [hmb,hs]
    linarith only [hroom,lreal]
  · apply physical_sheet_room P x true _ c k hel
    change 2*((((physicalSheet P x false).card - Fintype.card ↥S : ℕ) : ℝ)+c+1) ≤ k
    rw [hma,hs]
    linarith only [hroom,lreal]

end
end DenseVTSpanning
