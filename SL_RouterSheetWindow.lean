module

public import SL_HostCoreRectangles

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- The physical cut estimate remains effective at any positive window
up to one sixteenth of the sheet density. The mass decreases linearly
with the chosen window. -/
theorem physical_sheet_rectangle_at_window {n d k : ℕ} {P : Partition n}
    {G : SimpleGraph (V n)} (hcut : StrongCoverCuts G P d) (hkd : k ≤ d)
    (hk : 0 < k) (hdeg : ∀ u, CoreDegree G P u = k) (x : V n × Bool) (τ : ℝ)
    (hτ : 0 ≤ τ) :
    let A := physicalSheet P x false
    let B := physicalSheet P x true
    let t := (k : ℝ) / B.card
    τ ≤ t/16 → TwoSidedRectangle G.Adj A B (τ/160) (t*τ/320) τ := by
  intro A B t hτt
  have hkm := (physical_sheet_core_rectangles hcut hkd hk hdeg x).1
  have hm : (0 : ℝ) < B.card := Nat.cast_pos.mpr (hk.trans_le hkm)
  have htm : t*B.card = (k:ℝ) := div_mul_cancel₀ _ hm.ne'
  have hbal : A.card = B.card := physical_sheet_card_eq P hk hdeg x
  have row (u : V n) (hu : u ∈ A) : (B.filter (G.Adj u)).card = k :=
    physical_sheet_degrees P hdeg x false u hu
  have col (v : V n) (hv : v ∈ B) : (A.filter (fun u => G.Adj u v)).card = k := by
    have hvdeg : (A.filter (G.Adj v)).card = k := physical_sheet_degrees P hdeg x true v hv
    have heq : A.filter (fun u => G.Adj u v) = A.filter (G.Adj v) := by
      ext u
      simp only [Finset.mem_filter]
      exact and_congr_right (fun _ => G.adj_comm u v)
    exact (congrArg Finset.card heq).trans hvdeg
  have hcut' := sheet_mapped_cut hcut hkd x A B (physical_sheet_lifts P x false)
    (physical_sheet_lifts P x true)
  have hkd' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkd : (k:ℝ) ≤ d) hτ
  apply twoSidedRectangle_of_regular_cuts G.Adj A B k hbal row col ((d:ℝ)/80) _ _ _
    (by positivity) hcut'
  · linarith only [mul_le_mul_of_nonneg_right hτt hm.le, htm, Nat.cast_nonneg k (α := ℝ)]
  · linarith only [hkd']
  · have hh := congrArg (fun z : ℝ => z * τ) htm
    change t * ↑B.card * τ = (k:ℝ) * τ at hh
    linarith only [hh,hkd']

/-- A single budget for absent indices and incident faults pays the three
physical restrictions at the narrower window required by local routing. -/
theorem router_sheet_loss_conditions {m N k : ℕ} (hm : 0 < m) (hk : k ≤ m) (hN : N ≤ m)
    (c : ℝ) (hc : 0 ≤ c) :
    let t := (k:ℝ)/m
    let τ := t/131072
    let p := ((m-N : ℕ) : ℝ)
    p+c+1 ≤ t^2*m/100000000 →
    (1-(τ/160)/4)*(m:ℝ) ≤ N ∧ 2*(p+c+1) ≤ k ∧
      (c+1)*m ≤ (t*τ/320)*(m:ℝ)^2/2 := by
  intro t τ p hloss
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hm').mpr (Nat.cast_le.mpr hk)
  have htm : t*m = (k:ℝ) := div_mul_cancel₀ _ hm'.ne'
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hsum : p + N = (m:ℝ) := by dsimp only [p]; exact_mod_cast Nat.sub_add_cancel hN
  have sq := mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]) hm'.le
  have tn := mul_nonneg ht hm'.le
  have small : p+c+1 ≤ t*m/100000000 := by linarith only [hloss,sq]
  refine ⟨?_,?_,?_⟩
  · dsimp only [τ]
    linarith only [small,hsum,hc,tn]
  · linarith only [small,htm,tn]
  · dsimp only [τ]
    have h := mul_le_mul_of_nonneg_right (show c+1 ≤ t^2*m/100000000 by linarith only [hloss,hp]) hm'.le
    nlinarith only [h, sq_nonneg (t*(m:ℝ))]

end
end DenseVTSpanning
