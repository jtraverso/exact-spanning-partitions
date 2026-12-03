module

public import SL_HostCoreRectangles

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- A rescaled cut window on the original physical sheets. After restriction
and sampling its width is small compared with the certified minimum degree. -/
theorem narrow_physical_sheet_rectangles {n d k : ℕ} {P : Partition n} {G : SimpleGraph (V n)}
    (hcut : StrongCoverCuts G P d) (hkd : k ≤ d) (hk : 0 < k)
    (hd : ∀ u, CoreDegree G P u = k) (x : V n × Bool) :
    let A := physicalSheet P x false
    let B := physicalSheet P x true
    let m := B.card
    TwoSidedRectangle G.Adj A B (coreRectangleGain k m/32768) (coreRectangleMass k m/32768)
      (coreRectangleWindow k m/32768) := by
  let A := physicalSheet P x false
  let B := physicalSheet P x true
  let w := coreRectangleWindow k B.card
  have hkm := (physical_sheet_core_rectangles hcut hkd hk hd x).1
  have hm : (0:ℝ) < B.card := Nat.cast_pos.mpr (hk.trans_le hkm)
  have hw : 0 ≤ w := by dsimp [w,coreRectangleWindow]; positivity
  have wm : w*B.card = (k:ℝ)/16 := by dsimp [w,coreRectangleWindow]; field_simp <;> ring
  have kw := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hkd) hw
  have mass := congrArg (fun z : ℝ => w*z) wm
  have cols (v : V n) (hv : v ∈ B) : (A.filter (fun u => G.Adj u v)).card = k := by
    have eq : A.filter (fun u => G.Adj u v) = A.filter (G.Adj v) := by
      ext u; simp only [Finset.mem_filter]; exact and_congr_right (fun _ => G.adj_comm _ _)
    rw [eq]; exact physical_sheet_degrees P hd x true v hv
  apply twoSidedRectangle_of_regular_cuts G.Adj A B k (physical_sheet_card_eq P hk hd x)
    (fun u hu => physical_sheet_degrees P hd x false u hu) cols ((d:ℝ)/80) _ _ _ (by positivity)
    (sheet_mapped_cut hcut hkd x A B (physical_sheet_lifts P x false) (physical_sheet_lifts P x true))
  · change (w/32768)*B.card ≤ k
    nlinarith only [wm,Nat.cast_nonneg k (α := ℝ)]
  · change (k:ℝ)*(w/160/32768) ≤ _*(w/32768)/2
    nlinarith only [kw]
  · change (w^2/20/32768)*(B.card:ℝ) ≤ _*(w/32768)/4
    change w*(w*(B.card:ℝ))=w*((k:ℝ)/16) at mass
    nlinarith only [mass,kw]

/-- The sampled window from the rescaled sheets satisfies the local linkage
margin already at the lower degree supplied by sampling. -/
theorem sampled_sheet_linkage_window (k m i : ℕ) (hi : 0 < i) (him : i ≤ m) :
    4096*(2*(2*(coreRectangleWindow k m/32768))) ≤ ((k:ℝ)/(2*i))/2 := by
  have hI : (0:ℝ) < i := Nat.cast_pos.mpr hi
  have hM : (0:ℝ) < m := Nat.cast_pos.mpr (hi.trans_le him)
  unfold coreRectangleWindow
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr him) (Nat.cast_nonneg k),
    mul_nonneg (Nat.cast_nonneg k (α := ℝ)) hM.le]

end
end DenseVTSpanning
