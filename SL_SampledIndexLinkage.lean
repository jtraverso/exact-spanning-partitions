module

public import SL_UniformLinkage
public import SL_SixthLinkageScale
public import SL_ProjectedShortRoute

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

def narrowSampleGain (x : ℝ) := (1/(10240*32768))*x
def narrowSampleMass (x : ℝ) := (1/(655360*32768))*x^2
def narrowSampleWindow (x : ℝ) := x/(4*32768)

/-- A sampled pair of physical projections, with the actual parameters of
narrow sheet sampling, supports a spanning path family on the matched indices.
The orientation is the one used when decoding consecutive intact pairs. -/
theorem sampled_index_spanning_linkage : ∃ H : ℝ, 0 < H ∧
    ∀ {V W I : Type*} [Fintype V] [DecidableEq V] [DecidableEq W] [Fintype I] [DecidableEq I]
      (R : W → W → Prop) (e f : V ↪ W) (ends : I × Bool ↪ V) (r : I) (x δ : ℝ),
      0 < x → x ≤ 1 → x/2 ≤ δ → δ ≤ x → H ≤ x^6*Fintype.card V →
      TwoSidedRectangle R (Finset.univ.map e) (Finset.univ.map f) (narrowSampleGain x)
        (narrowSampleMass x) (narrowSampleWindow x) →
      (∀ i, neighborCountRange (Finset.univ.map f) (R (e i)) δ 2) →
      (∀ j, neighborCountRange (Finset.univ.map e) (fun u => R u (f j)) δ 2) →
      ((Fintype.card I-1:ℕ):ℝ) ≤ (narrowSampleGain x)^2*Fintype.card V/128 →
      ∃ body : I → List V,
        (∀ i, (prescribedPathVertices ends body i).IsChain (fun v w => R (e w) (f v)) ∧
          (prescribedPathVertices ends body i).Nodup) ∧
        (∀ v, ∃! i, v ∈ prescribedPathVertices ends body i) ∧
        ∀ i, i ≠ r → (body i).length = 4*hamiltonLadderIndex (narrowSampleGain x) := by
  obtain ⟨H,hH,pay⟩ := sixth_order_pays_local_linkage (1/(10240*32768)) (1/(655360*32768))
    (1/4) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨H,hH,?_⟩
  intro V W I _ _ _ _ _ R e f ends r x δ hx hx1 hlo hhi horder rect rows cols count
  classical
  let m := Fintype.card V
  let D := fun u v => R (e v) (f u)
  let a := min (3*δ) 1
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hr := rectangle_pullback R e f Finset.univ Finset.univ _ _ _ rect
  have tc := rectangle_transpose _ Finset.univ _ _ _ hr
  have fromR (i : V) : (m:ℝ)*(δ/2) ≤ ((Finset.univ.filter (fun j => D j i)).card:ℝ) := by
    simpa [neighborCountRange,D,m,Finset.filter_map,Function.comp_def] using (rows i).1
  have fromC (i : V) : (m:ℝ)*(δ/2) ≤ ((Finset.univ.filter (D i)).card:ℝ) ∧
      ((Finset.univ.filter (D i)).card:ℝ) ≤ (m:ℝ)*(3*δ) := by
    simpa [neighborCountRange,D,m,Finset.filter_map,Function.comp_def,show (2:ℝ)+1=3 by norm_num] using cols i
  have low : ((1/4)*x)*m ≤ (m:ℝ)*(δ/2) := by nlinarith only [mul_le_mul_of_nonneg_right hlo m0]
  have cap (i : V) : ((Finset.univ.filter (D i)).card:ℝ) ≤ a*m := by
    dsimp only [a]
    rw [min_mul_of_nonneg _ _ m0]
    exact le_min (by simpa only [mul_comm] using (fromC i).2)
      (by simpa [m] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (Finset.univ.filter (D i))))
  have xx : x^2 ≤ x := by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx1)]
  apply uniform_local_spanning_linkage D ends r (narrowSampleGain x) (narrowSampleMass x)
    (narrowSampleWindow x) ((1/4)*x) a (by dsimp [narrowSampleMass]; positivity)
    (by dsimp [narrowSampleGain,narrowSampleMass]; nlinarith only [xx,hx.le])
    (by dsimp [narrowSampleGain,narrowSampleWindow]; linarith only [hx.le])
    (by dsimp [narrowSampleWindow]; linarith only [hx.le])
    (le_min (by linarith only [hlo,hx.le]) (by linarith only [hx1])) (min_le_right _ _)
    tc (fun i => low.trans (fromC i).1) (fun i => low.trans (fromR i)) cap count
  exact pay x a m hx hx1 ((min_le_left _ _).trans (by linarith only [hhi])) horder

end
end DenseVTSpanning
