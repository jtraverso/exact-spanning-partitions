module

public import SL_F03Statements
public import SL_CoreRectangleParameters

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Transitivity transports an entire coarse fibre bijectively to any other.
Consequently the exact physical fibre size is the host order divided by r. -/
theorem physical_block_order {n : ℕ} {G : SimpleGraph (V n)} {α : ℝ} (P : Partition n)
    (hG : Host α G) (hP : Admissible α G P) (i : Fin P.r) :
    P.r * (Finset.univ.filter (fun u => P.block u = i)).card = n := by
  let F (j : Fin P.r) := Finset.univ.filter (fun u => P.block u = j)
  obtain ⟨u,hu⟩ := hP.2.2.1 i
  have hall (j : Fin P.r) : (F i).card = (F j).card := by
    obtain ⟨v,hv⟩ := hP.2.2.1 j
    obtain ⟨e,he,huv⟩ := hG.2.1 u v
    have hf (w : V n) : w ∈ F i ↔ e w ∈ F j := by
      have hiff := (hP.2.2.2.1 e he w u).1
      rw [huv,hu,hv] at hiff
      simpa only [F, Finset.mem_filter, Finset.mem_univ, true_and] using hiff.symm
    refine Finset.card_bij (fun w _ => e w) (fun w hw => (hf w).mp hw)
      (fun _ _ _ _ h => e.injective h) ?_
    intro w hw
    exact ⟨e.symm w, (hf (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩
  have hmap : ((Finset.univ : Finset (V n)) : Set (V n)).MapsTo P.block
      (Finset.univ : Finset (Fin P.r)) := fun _ _ => Finset.mem_univ _
  have hsum : n = ∑ j : Fin P.r, (F j).card := by
    simpa only [F, Finset.card_univ, Fintype.card_fin] using Finset.card_eq_sum_card_fiberwise hmap
  calc
    _ = ∑ _j : Fin P.r, (F i).card := by simp [F]
    _ = ∑ j : Fin P.r, (F j).card := Finset.sum_congr rfl (fun j _ => hall j)
    _ = n := hsum.symm

/-- Projection is injective on a single sheet. Its population uses at most
one lift per vertex of its physical coarse fibre. -/
theorem physical_sheet_order_bound {n : ℕ} {G : SimpleGraph (V n)} {α : ℝ}
    (P : Partition n) (hG : Host α G) (hP : Admissible α G P)
    (x : V n × Bool) (b : Bool) (S : Finset (V n × Bool))
    (hs : ∀ z ∈ S, SameLift P x z ∧ z.2 = b) : P.r*S.card ≤ n := by
  let F := Finset.univ.filter (fun v => P.block v = P.block x.1)
  have him : S.card = (S.image Prod.fst).card := by
    refine Finset.card_bij (fun z _ => z.1) (fun z hz => Finset.mem_image.mpr ⟨z,hz,rfl⟩)
      (fun z hz w hw he => Prod.ext he ((hs z hz).2.trans (hs w hw).2.symm)) ?_
    intro v hv
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hv
    exact ⟨z,hz,he⟩
  have hcard : S.card ≤ F.card := by
    rw [him]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hs z hz).1.1).symm⟩
  exact (Nat.mul_le_mul_left P.r hcard).trans_eq (physical_block_order P hG hP (P.block x.1))

/-- The actual core parameters on a sheet have density scale αr. This uses
the retained 7/8 degree and the host-wide bound on that sheet's size. -/
theorem core_rectangle_density_scale {α : ℝ} {n r m d k : ℕ}
    (ha : 0 ≤ α) (hm : 0 < m) (hsize : r*m ≤ n)
    (hdegree : α*(n:ℝ) ≤ d) (hkeep : 7*(d:ℝ)/8 ≤ k) :
    7*α*r/128 ≤ coreRectangleWindow k m ∧
    7*α*r/20480 ≤ coreRectangleGain k m ∧
    (7*α*r/128)^2/20 ≤ coreRectangleMass k m := by
  have hmR : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs : (r:ℝ)*m ≤ n := by exact_mod_cast hsize
  have hcharge := mul_le_mul_of_nonneg_left hs ha
  have ht : 7*α*r/128 ≤ coreRectangleWindow k m := by
    unfold coreRectangleWindow
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hcharge,hdegree,hkeep]
  have hpos : 0 ≤ 7*α*r/128 := by positivity
  have hpow := pow_le_pow_left₀ hpos ht 2
  refine ⟨ht, ?_, ?_⟩
  · unfold coreRectangleGain
    linarith only [ht]
  · unfold coreRectangleMass
    linarith only [hpow]

end
end DenseVTSpanning
