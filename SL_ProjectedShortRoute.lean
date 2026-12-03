module

public import SL_RobustShortRoutes
public import SL_ProjectedLayerCertificate

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- The middle-window condition on either side makes the rectangle property
invariant under transposition on a common carrier. -/
theorem rectangle_transpose {V : Type*} [DecidableEq V] (R : V → V → Prop)
    (A : Finset V) (g b τ : ℝ) (h : TwoSidedRectangle R A A g b τ) :
    TwoSidedRectangle (fun u v => R v u) A A g b τ := by
  refine ⟨rfl,?_⟩
  intro X hX Y hY hmid hnear
  have hmass := h.2 Y hY X hX hmid.symm (by simpa only [add_comm] using hnear)
  have he : (rectangleEdges R Y X).card = (rectangleEdges (fun u v => R v u) X Y).card := by
    apply Finset.card_bij (fun z _ => (z.2,z.1))
    · intro z hz
      obtain ⟨h,hR⟩ := Finset.mem_filter.mp hz
      obtain ⟨hy,hx⟩ := Finset.mem_product.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hR⟩
    · intro x _ y _ he
      exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    · intro z hz
      obtain ⟨h,hR⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
      exact ⟨(z.2,z.1),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,hR⟩,rfl⟩
  rwa [← he]

/-- Explicit bounded choice of the exact path length. It is at least five
and one modulo four, as required for an alternating ladder spine. -/
theorem spine_order_budget (g b m : ℝ) (hg : 0 < g) (hg1 : g ≤ 1)
    (hsize : 20 < b*m*g) :
    ∃ h : ℕ, 4 ≤ h ∧ h%4=0 ∧ 2 < (h:ℝ)*g ∧ (h:ℝ)+2 < b*m/2 ∧ (h:ℝ) ≤ 8/g := by
  let k := ⌊1/g⌋₊
  have hv : 1/g*g = 1 := div_mul_cancel₀ _ hg.ne'
  have hlo : (k:ℝ) ≤ 1/g := Nat.floor_le (by positivity)
  have hhi : 1/g < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have ha := mul_le_mul_of_nonneg_right hlo hg.le
  have hb := mul_lt_mul_of_pos_right hhi hg
  refine ⟨4*(k+1),by omega,by omega,?_,?_,?_⟩
  · push_cast
    nlinarith only [hb,hv]
  · push_cast
    by_contra! hn
    have hx := mul_le_mul_of_nonneg_right hn hg.le
    nlinarith only [ha,hv,hsize,hg1,hx]
  · push_cast
    apply (le_div_iff₀ hg).mpr
    nlinarith only [ha,hv,hg1]

/-- On a sampled block with two independent physical embeddings, fixed signs
select a directed route or any alternating spine. Its vertices are distinct
indices of the actual layer and all of its steps use the physical relation. -/
theorem projected_short_route {I U V : Type*} [DecidableEq I] [DecidableEq U] [DecidableEq V]
    (R : U → V → Prop) (e : I ↪ U) (f : I ↪ V) (A W : Finset I)
    (g b τ a K : ℝ) (hA : 0 < A.card) (hg : 0 < g) (hg1 : g ≤ 1) (hb : 0 < b)
    (hgt : g ≤ τ) (hbt : b/2 ≤ τ) (hdeg : 2*τ ≤ a/2)
    (hrect : TwoSidedRectangle R (A.map e) (A.map f) g b τ)
    (hL : ∀ u ∈ A.map e, neighborCountRange (A.map f) (R u) a K)
    (hR : ∀ v ∈ A.map f, neighborCountRange (A.map e) (fun u => R u v) a K)
    (hW : (W.card : ℝ) ≤ g*A.card/2) (hsize : 20 < b*A.card*g)
    (s v : I) (hs : s ∈ A \ W) (hv : v ∈ A \ W) (hsv : s ≠ v) (back : ℕ → Bool) :
    ∃ h : ℕ, 4 ≤ h ∧ h%4=0 ∧ (h:ℝ) ≤ 8/g ∧ ∃ p : Fin (h+2) ↪ I,
      (∀ i, p i ∈ A \ W) ∧ p ⟨0,by omega⟩ = s ∧ p ⟨h+1,by omega⟩ = v ∧
        ∀ i j : Fin (h+2), i.val+1=j.val →
          (if back i.val then R (e (p j)) (f (p i)) else R (e (p i)) (f (p j))) := by
  let D (x y : I) := R (e x) (f y)
  let E (i : ℕ) (x y : I) := if back i then D y x else D x y
  have hbase : TwoSidedRectangle D A A g b τ := rectangle_pullback R e f A A g b τ hrect
  have htranspose := rectangle_transpose D A g b τ hbase
  have ef (i : ℕ) (hb : back i ≠ true) : E i = D := by
    funext x y
    simp [E,hb]
  have et (i : ℕ) (hb : back i = true) : E i = (fun x y => D y x) := by
    funext x y
    simp [E,hb]
  have hr (i : ℕ) : @TwoSidedRectangle I I (E i)
      (fun x y => Classical.propDecidable (E i x y)) A A g b τ := by
    by_cases he : back i=true
    · rw [et i he]
      exact htranspose
    · rw [ef i he]
      exact hbase
  have hγ : 2*τ*(A.card:ℝ) ≤ A.card*(a/2) := by
    linarith only [mul_le_mul_of_nonneg_right hdeg (Nat.cast_nonneg A.card : (0:ℝ)≤A.card)]
  have degOut (u : I) (hu : u ∈ A) : 2*τ*(A.card:ℝ) ≤ ((A.filter (D u)).card:ℝ) := by
    apply hγ.trans
    have ht := (hL (e u) (Finset.mem_map.mpr ⟨u,hu,rfl⟩)).1
    simpa only [D,Finset.filter_map,Finset.card_map,Function.comp_def] using ht
  have degIn (v : I) (hv : v ∈ A) : 2*τ*(A.card:ℝ) ≤ ((A.filter (fun u => D u v)).card:ℝ) := by
    apply hγ.trans
    have ht := (hR (f v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩)).1
    simpa only [D,Finset.filter_map,Finset.card_map,Function.comp_def] using ht
  obtain ⟨h,h4,hmod,hlen,hq,hcap⟩ := spine_order_budget g b A.card hg hg1 hsize
  refine ⟨h,h4,hmod,hcap,?_⟩
  apply simple_route_of_rectangles E A W s v g b τ h hA hb hg hgt hbt hW hr ?_ ?_ hlen hq hs hv hsv
  · by_cases he : back 0=true
    · rw [et 0 he]
      exact degIn s (Finset.mem_sdiff.mp hs).1
    · rw [ef 0 he]
      exact degOut s (Finset.mem_sdiff.mp hs).1
  · intro i u hu
    by_cases he : back i=true
    · rw [et i he]
      exact degOut u hu
    · rw [ef i he]
      exact degIn u hu

end
end DenseVTSpanning
