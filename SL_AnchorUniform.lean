module

public import SL_ReviewSolutionInterface
public import SL_AnchorRequest
public import SL_AnchorGaps
public import SL_AnchorNeighbours
public import SL_AnchorCount
public import SL_AnchorScale
public import SL_AnchorObstruction
public import SL_PairedHostRouting

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section

theorem anchor_gap_charge {n k h L : ℕ} {G : SimpleGraph (V n)} {F : Finset (V n)}
    {A : AnchorRequest n k h} (hc : AnchorCompatible G F L A) : k*L ≤ n := by
  have hs : (∑ _i : Fin k, L) ≤ ∑ i, A.base.order i :=
    Finset.sum_le_sum (fun i _ => hc.minOrder i)
  have hk : k*L ≤ ∑ i, A.base.order i := by simpa [Nat.mul_comm] using hs
  have sum := hc.total
  omega

/-- Realize any permutation of marked segments together with all the ordinary
components on the same preselected partition and the same surviving vertices. -/
theorem anchor_routes_of_routesAt {n L : ℕ} {G : SimpleGraph (V n)}
    {P : Partition n} {a ε : ℝ} (ha : 0 < a) (three : 3 ≤ L)
    (density : ε ≤ a/8) (scale : 16 ≤ a * (L : ℝ))
    (admissible : Admissible a G P) (routes : RoutesAt ε L G P) :
    AnchorRoutesAt ε L G P := by
  classical
  intro F J budget k h A hc
  have room := anchorNeighbourRoom ha.le density scale (anchor_gap_charge hc) (anchorFixed_bound A)
  obtain ⟨b, injective, fresh, valid, _⟩ :=
    selectAnchorNeighbours A.root admissible budget
      (fun j => hc.fixedSafe _ (anchor_root_mem_fixed A j))
      (by simpa only [Fintype.card_fin] using room)
  have routed := routes F J budget k (anchorRefined A b)
    (anchorRefined_compatible A b hc injective fresh valid)
  exact anchorPhysical_of_refined A b (fun j => three.trans (hc.minOrder (A.slot j))) valid routed

theorem x06_anchored : X06Anchored := by
  obtain ⟨C,c,hC,hc,hosts⟩ := e18Upper_proof
  let d := min c (1/8:ℝ)
  have hd : 0 < d := lt_min hc (by norm_num)
  have hdc : d ≤ c := min_le_left _ _
  have hd8 : d ≤ 1/8 := min_le_right _ _
  refine ⟨max C 20, d, hC.trans_le (le_max_left _ _), hd, ?_⟩
  intro a ha ha2
  have ha1 : a ≤ 1 := by linarith
  obtain ⟨L,N,h3,hLC,hNC,hs⟩ := hosts a ha ha2
  obtain ⟨M,hLM,scale,hMC⟩ := anchor_order_threshold ha ha1 hLC
  have ha3 : a^3 ≤ a := by
    have h2 : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le ha1 2
    nlinarith only [mul_le_mul_of_nonneg_right h2 ha.le]
  have density : d*a^3 ≤ a/8 := by
    have hp := mul_le_mul_of_nonneg_right hd8 (pow_nonneg ha.le 3)
    linarith only [hp,ha3]
  refine ⟨M,N,h3.trans hLM,hMC,hNC.trans (le_max_left _ _),?_⟩
  intro n G hn host
  obtain ⟨P,hP,cut,route,_⟩ := hs n G hn host
  have reduced : RoutesAt (d*a^3) M G P := by
    intro F J budget k R compat
    obtain ⟨hj,jc,jlocal,jcost⟩ := budget
    exact route F J ⟨hj,jc,jlocal,jcost.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdc
        (pow_nonneg ha.le 3)) (Nat.cast_nonneg n))⟩ k R (compatible_lower_order hLM compat)
  refine ⟨P,hP,?_,reduced,anchor_routes_of_routesAt ha (h3.trans hLM) density scale hP reduced⟩
  classical
  intro x S
  dsimp only
  intro hS
  refine le_trans ?_ (cut x S hS)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdc ha.le) (Nat.cast_nonneg n)) (Nat.cast_nonneg _)

end
end DenseVTSpanning
