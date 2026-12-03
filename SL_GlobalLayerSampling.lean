module

public import SL_SixthLayerThreshold
public import SL_SimultaneousLayers
public import SL_Budgets

@[expose] public section
namespace DenseVTSpanning.PermutationSampling

open scoped BigOperators Classical
noncomputable section

/-- Clipping the local density at one also permits a free pool smaller
than the original core degree. The structural bound on rα is used here. -/
theorem clipped_pool_density {α r m n k : ℝ} (hα : 0 ≤ α) (hm : 0 < m)
    (hblocks : r*α ≤ 8/7) (hsize : r*m ≤ n) (hdegree : 7*α*n/8 ≤ k) :
    7*α*r/8 ≤ min 1 (k/m) := by
  apply le_min
  · linarith only [hblocks]
  · apply (le_div_iff₀ hm).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsize hα,hdegree]

/-- A component of the prescribed global sixth-power order pays the
threshold on the actual local density even after losing a factor 16r. -/
theorem component_pays_sample_threshold {α r x H ell s : ℝ} (hα : 0 < α)
    (hr : 1 ≤ r) (hH : 0 ≤ H) (hx : 7*α*r/8 ≤ x)
    (hell : 16*H/(7*α/8)^6 ≤ ell) (hs : ell/(16*r) ≤ s) : H/x^6 ≤ s := by
  have hr0 : 0 < r := by linarith
  have hscaled : 0 < 7*α/8 := by positivity
  have hx' : (7*α/8)*r ≤ x := by linarith only [hx]
  have hpow := pow_le_pow_left₀ (mul_nonneg hscaled.le hr0.le) hx' 6
  calc
    H/x^6 ≤ H/((7*α/8)*r)^6 :=
      div_le_div_of_nonneg_left hH (pow_pos (mul_pos hscaled hr0) _) hpow
    _ ≤ ell/(16*r) := componentOrderPaysLocalBudget hscaled hr hH hell
    _ ≤ s := hs

/-- At positive local density x, the graph matrix and its prescribed anchor
rows suffice for exact simultaneous sampling at order H/x⁶. The witness
length, the logarithmic union budget and the local lemma rate are supplied
internally, uniformly for every number of groups. -/
theorem sixth_power_simultaneous_good_layers (cg cb ca C : ℝ)
    (hg0 : 0 < cg) (hb0 : 0 < cb) (ha0 : 0 < ca) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧
      ∀ {V I : Type*} [Fintype V] [LinearOrder V] [Nonempty V] [Fintype I] [Nonempty I]
      (A : I → Type*) [∀ i, Fintype (A i)] (sizes : I → ℕ)
      (M : I → Bool → V → V → ℝ) (anchor : ∀ i, Bool → A i → V → ℝ)
      (x g β τ a K : ℝ), 0 < x → x ≤ 1 → cg*x ≤ g → cb*x^2 ≤ β → ca*x ≤ a →
      g ≤ 1 → β ≤ g → g ≤ τ → a ≤ 1 →
      (∀ i, H/x^6 ≤ (sizes i : ℝ)) → (∀ i, (Fintype.card (A i) : ℝ) ≤ C*sizes i) →
      (∀ i, JointLayerSource (M i) (anchor i) g β τ a K) → ∑ i, sizes i = Fintype.card V →
      ∃ W : I → Finset V,
        (∀ i, (W i).card = sizes i ∧ JointLayerGood (M i) (anchor i) (W i) g β τ a K) ∧
        ∀ v, ∃! i, v ∈ W i := by
  obtain ⟨c,H,hc,hH,h⟩ := sixth_power_layer_threshold cg cb ca C hg0 hb0 ha0 hC
  refine ⟨H,hH,?_⟩
  intro V I _ _ _ _ _ A _ sizes M anchor x g β τ a K hx hx1 hg hb ha hg1 hbg hgt ha1 hs hA hsource htotal
  have budgets (i : I) := h x g β a (sizes i) (Fintype.card (A i)) hx hx1 hg hb ha (hs i) (hA i)
  have base := budgets (Classical.choice (inferInstance : Nonempty I))
  exact simultaneous_good_layers A sizes M anchor g β τ a K hg1
    ((mul_pos hb0 (sq_pos_of_pos hx)).trans_le hb) hbg hgt ((mul_pos ha0 hx).le.trans ha) ha1
    _ base.1 base.2.1 hsource (fun i => (budgets i).2.2.2.2.1) htotal _
    base.2.2.1 base.2.2.2.1 (fun i => (budgets i).2.2.2.2.2.1)
    (fun i => (budgets i).2.2.2.2.2.2)

end
end DenseVTSpanning.PermutationSampling
