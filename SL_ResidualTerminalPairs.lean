module

public import SL_ResidualSingletons

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {I V T : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]

/-- Both ends of a matched pair incident to a terminal are assigned to
that terminal's layer. The count is exactly the number of physical
terminals in the two sheets, including pairs touched on either side. -/
def matchedTerminalPairs (e f : I ↪ V) (D : Finset V) : Finset I :=
  matchedHit e D ∪ matchedHit f D

theorem matchedTerminalPairs_spec (e f : I ↪ V) (F D : Finset V)
    (hFD : Disjoint F D) (hprotect : ∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D))
    (A : Finset V) (hA : A ⊆ D) :
    (matchedTerminalPairs e f A).card = ((Finset.univ.map e) ∩ A).card +
      ((Finset.univ.map f) ∩ A).card ∧
    ∀ i ∈ matchedTerminalPairs e f A, e i ∉ F ∧ f i ∉ F := by
  have hdis : Disjoint (matchedHit e A) (matchedHit f A) := by
    apply Finset.disjoint_left.mpr
    intro i hl hr
    exact hprotect i ⟨Finset.mem_union_right _ (hA (Finset.mem_filter.mp hl).2),
      Finset.mem_union_right _ (hA (Finset.mem_filter.mp hr).2)⟩
  refine ⟨by rw [matchedTerminalPairs,Finset.card_union_of_disjoint hdis,matchedHit_card,matchedHit_card],?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with he|hf
  · have heD := hA (Finset.mem_filter.mp he).2
    exact ⟨fun h => Finset.disjoint_left.mp hFD h heD,fun h =>
      hprotect i ⟨Finset.mem_union_right _ heD,Finset.mem_union_left _ h⟩⟩
  · have hfD := hA (Finset.mem_filter.mp hf).2
    exact ⟨fun h => hprotect i ⟨Finset.mem_union_left _ h,Finset.mem_union_right _ hfD⟩,
      fun h => Finset.disjoint_left.mp hFD h hfD⟩

/-- For a global partition of the true terminals each terminal-incident
matched pair belongs to exactly one layer. -/
theorem matchedTerminalPairs_unique (e f : I ↪ V) (F D : Finset V)
    (hprotect : ∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D))
    (layer : T → Finset V) (hsub : ∀ t, layer t ⊆ D)
    (howner : ∀ v ∈ D, ∃! t, v ∈ layer t) :
    ∀ i ∈ matchedTerminalPairs e f D, ∃! t, i ∈ matchedTerminalPairs e f (layer t) := by
  intro i hi
  have own (a b : I ↪ V) (h : a i ∈ D) (hno : b i ∉ D) :
      ∃! t, i ∈ matchedTerminalPairs a b (layer t) := by
    obtain ⟨t,ht,hu⟩ := howner _ h
    refine ⟨t,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩),?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with ha|hb
    · exact hu z (Finset.mem_filter.mp ha).2
    · exact (hno (hsub z (Finset.mem_filter.mp hb).2)).elim
  rcases Finset.mem_union.mp hi with he|hf
  · have heD := (Finset.mem_filter.mp he).2
    exact own e f heD (fun hfD => hprotect i ⟨Finset.mem_union_right _ heD,Finset.mem_union_right _ hfD⟩)
  · have hfD := (Finset.mem_filter.mp hf).2
    have hh := own f e hfD (fun heD => hprotect i ⟨Finset.mem_union_right _ heD,Finset.mem_union_right _ hfD⟩)
    simpa only [matchedTerminalPairs,Finset.union_comm (matchedHit f _)] using hh

/-- Partition a single surviving physical sheet into terminal-incident pairs,
singletons, and the intact subpool supplied to the sampler. All three
parts are disjoint even when several layers have no terminals or slots. -/
theorem survivor_matched_sheet_partition (e f : I ↪ V) (F D : Finset V) (Q : Finset I)
    (hFD : Disjoint F D) (hprotect : ∀ i, ¬ (e i ∈ F ∪ D ∧ f i ∈ F ∪ D))
    (hQ : Q ⊆ freePairPool e f (F ∪ D)) :
    let terminals := (matchedTerminalPairs e f D).map e
    let singles := matchedSingletonPool e f F Q
    let intact := ((freePairPool e f (F ∪ D)) \ Q).map e
    (Finset.univ.map e) \ F = terminals ∪ singles ∪ intact ∧
      Disjoint terminals singles ∧ Disjoint terminals intact ∧ Disjoint singles intact := by
  intro terminals singles intact
  have tmem (i : I) : e i ∈ terminals ↔ e i ∈ D ∨ f i ∈ D := by
    simp [terminals,matchedTerminalPairs,matchedHit]
  have smem (i : I) : e i ∈ singles ↔ f i ∈ F ∨ i ∈ Q := by
    simp [singles,matchedSingletonPool,matchedHit]
  have imem (i : I) : e i ∈ intact ↔ (e i ∉ F ∪ D ∧ f i ∉ F ∪ D) ∧ i ∉ Q := by
    simp only [intact,Finset.mem_map',Finset.mem_sdiff,freePairPool_endpoints]
  have inRange (a : Finset I) {v : V} (hv : v ∈ a.map e) : ∃ i, e i = v := by
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp hv
    exact ⟨i,he⟩
  have fromT {v : V} (h : v ∈ terminals) := inRange _ h
  have fromS {v : V} (h : v ∈ singles) := inRange _ h
  have fromI {v : V} (h : v ∈ intact) := inRange _ h
  have qfree (i : I) (h : i ∈ Q) := (freePairPool_endpoints _ _ _ _).mp (hQ h)
  have ts : Disjoint terminals singles := by
    apply Finset.disjoint_left.mpr
    intro v ht hs
    obtain ⟨i,rfl⟩ := fromT ht
    rcases (tmem i).mp ht with hd|hd <;> rcases (smem i).mp hs with hf|hq
    · exact hprotect i ⟨Finset.mem_union_right _ hd,Finset.mem_union_left _ hf⟩
    · exact (qfree i hq).1 (Finset.mem_union_right _ hd)
    · exact Finset.disjoint_left.mp hFD hf hd
    · exact (qfree i hq).2 (Finset.mem_union_right _ hd)
  have ti : Disjoint terminals intact := by
    apply Finset.disjoint_left.mpr
    intro v ht hi
    obtain ⟨i,rfl⟩ := fromT ht
    obtain ⟨⟨he,hf⟩,_⟩ := (imem i).mp hi
    exact ((tmem i).mp ht).elim (fun h => he (Finset.mem_union_right _ h))
      (fun h => hf (Finset.mem_union_right _ h))
  have si : Disjoint singles intact := by
    apply Finset.disjoint_left.mpr
    intro v hs hi
    obtain ⟨i,rfl⟩ := fromS hs
    obtain ⟨⟨_,hf⟩,hn⟩ := (imem i).mp hi
    exact ((smem i).mp hs).elim (fun h => hf (Finset.mem_union_left _ h)) hn
  refine ⟨?_,ts,ti,si⟩
  ext v
  constructor
  · intro hv
    obtain ⟨hm,hF⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨i,rfl⟩ := inRange _ hm
    by_cases ht : e i ∈ D ∨ f i ∈ D
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((tmem i).mpr ht))
    by_cases hs : f i ∈ F ∨ i ∈ Q
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((smem i).mpr hs))
    apply Finset.mem_union_right _ ((imem i).mpr ?_)
    simp only [Finset.mem_union,not_or] at *
    exact ⟨⟨⟨hF,ht.1⟩,⟨hs.1,ht.2⟩⟩,hs.2⟩
  · intro hv
    rcases Finset.mem_union.mp hv with hx|hi
    · rcases Finset.mem_union.mp hx with ht|hs
      · obtain ⟨i,rfl⟩ := fromT ht
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
        have hm : i ∈ matchedTerminalPairs e f D := by simpa only [terminals,Finset.mem_map'] using ht
        exact ((matchedTerminalPairs_spec e f F D hFD hprotect D (Finset.Subset.refl _)).2 i hm).1
      · obtain ⟨i,rfl⟩ := fromS hs
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,fun h =>
          (Finset.disjoint_left.mp (matchedSingletonPool_spec e f F D Q hprotect hQ).2.1 hs)
            (Finset.mem_union_left _ h)⟩
    · obtain ⟨i,rfl⟩ := fromI hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,fun h =>
        ((imem i).mp hi).1.1 (Finset.mem_union_left _ h)⟩

end
end DenseVTSpanning
