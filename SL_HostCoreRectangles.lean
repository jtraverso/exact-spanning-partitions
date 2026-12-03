module

public import SL_BoundaryProjection
public import SL_PhysicalSheets
public import SL_PhysicalBlockScale

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

theorem physical_sheet_lifts {n : ℕ} (P : Partition n) (x : V n × Bool) (b : Bool) :
    (physicalSheet P x b).map (sheetEmbedding b) = blockSheet P x b := by
  ext z
  rcases z with ⟨v,c⟩
  simp only [blockSheet,physicalSheet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  constructor
  · rintro ⟨u,hu,he⟩
    change (u,b) = (v,c) at he
    cases he
    exact ⟨hu,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨v,h,rfl⟩

theorem physical_sheet_core_rectangles {n d k : ℕ} {P : Partition n} {G : SimpleGraph (V n)}
    (hcut : StrongCoverCuts G P d) (hkd : k ≤ d) (hk : 0 < k)
    (hdegree : ∀ u, CoreDegree G P u = k) (x : V n × Bool) :
    let A := physicalSheet P x false
    let B := physicalSheet P x true
    k ≤ B.card ∧ TwoSidedRectangle G.Adj A B
      (coreRectangleGain k B.card) (coreRectangleMass k B.card) (coreRectangleWindow k B.card) := by
  let A := physicalSheet P x false
  let B := physicalSheet P x true
  have hbal : A.card = B.card := physical_sheet_card_eq P hk hdegree x
  have row (u : V n) (hu : u ∈ A) : (B.filter (G.Adj u)).card = k :=
    physical_sheet_degrees P hdegree x false u hu
  have col (v : V n) (hv : v ∈ B) : (A.filter (fun u => G.Adj u v)).card = k := by
    have hvdeg : (A.filter (G.Adj v)).card = k := physical_sheet_degrees P hdegree x true v hv
    have heq : A.filter (fun u => G.Adj u v) = A.filter (G.Adj v) := by
      ext u
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => G.adj_comm u v)
    exact (congrArg Finset.card heq).trans hvdeg
  have hself : x.1 ∈ physicalSheet P x x.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,fun _ => Iff.rfl⟩
  have hkb : k ≤ B.card := by
    cases hb : x.2
    · rw [hb] at hself
      exact (row _ hself).symm.le.trans (Finset.card_filter_le _ _)
    · rw [hb] at hself
      exact ((col _ hself).symm.le.trans (Finset.card_filter_le _ _)).trans_eq hbal
  refine ⟨hkb,core_twoSidedRectangle_of_cut G.Adj A B k d (hk.trans_le hkb) hkd hbal row col ?_⟩
  exact sheet_mapped_cut hcut hkd x A B (physical_sheet_lifts P x false) (physical_sheet_lifts P x true)

/-- Every host has one admissible partition before the faults, with actual
two-sided rectangles for the original graph adjacency on every physical
sheet pair. The gains and masses have scale αr and (αr)², respectively. -/
theorem host_physical_rectangles {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)}
    (hG : Host α G) (ha : 0 < α) (hn : 0 < n) :
    ∃ (P : Partition n) (k : ℕ), Admissible α G P ∧ TruncatedCuts α (1/80) G P ∧
      0 < k ∧ (∀ u, CoreDegree G P u = k) ∧ (P.r : ℝ)*α ≤ 8/7 ∧
      ∀ x : V n × Bool, let A := physicalSheet P x false
        let B := physicalSheet P x true
        k ≤ B.card ∧ TwoSidedRectangle G.Adj A B (coreRectangleGain k B.card)
          (coreRectangleMass k B.card) (coreRectangleWindow k B.card) ∧
        7*α*P.r/20480 ≤ coreRectangleGain k B.card ∧
        (7*α*P.r/128)^2/20 ≤ coreRectangleMass k B.card := by
  obtain ⟨d,P,k,hd,hP,htr,h78,hkd,hreg,hr,hcut⟩ := host_strong_invariant_partition hG ha hn
  let u : V n := ⟨0,hn⟩
  have had : α*(n:ℝ) ≤ d := (hG.2.2 u).trans_eq (congrArg Nat.cast (hd u))
  have hk : 0 < k := Nat.cast_pos.mp (show (0:ℝ) < k by
    linarith only [h78,had,mul_pos ha (Nat.cast_pos.mpr hn : (0:ℝ)<n)])
  refine ⟨P,k,hP,htr,hk,hreg,hr,?_⟩
  intro x
  let B := physicalSheet P x true
  obtain ⟨hkm,hR⟩ := physical_sheet_core_rectangles hcut hkd hk hreg x
  have hsize := physical_sheet_order_bound P hG hP x true (blockSheet P x true) (by
    intro z hz; simpa [blockSheet] using hz)
  rw [← physical_sheet_lifts P x true,Finset.card_map] at hsize
  have sc := core_rectangle_density_scale ha.le (hk.trans_le hkm) hsize had h78
  exact ⟨hkm,hR,sc.2.1,sc.2.2⟩

end
end DenseVTSpanning
