module

public import SL_CyclesToPaths
public import SL_QuantitativeReduction

@[expose] public section
namespace DenseVTSpanning
open scoped Classical
noncomputable section

/-- The quantitative router restricted to prescribed pairs. The cut estimate
and routing budget refer to the same partition fixed before the request. -/
def QuantitativePathRoutes : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1/2 →
    ∃ L N : ℕ, 3 ≤ L ∧ (L : ℝ)*α^6 ≤ C ∧ (N : ℝ)*α^6 ≤ C ∧
      ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host α G →
        ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α c G P ∧
          ∀ (F : Finset (V n)) (J : SimpleGraph (V n)), Budget (c*α^3) P G F J 0 →
            ∀ (t : ℕ) (R : Request n t), Compatible G F L R →
              (∀ i, ∃ a b, R.ends i = some (a,b)) → PhysicalPartition G J F R

/-- At the level of the frozen upper target, restricting to path-only input
costs an absolute constant in the sixth-power estimate and preserves the
cubic exponent and the choice of partition. -/
theorem e18Upper_iff_quantitativePathRoutes : E18Upper ↔ QuantitativePathRoutes := by
  rw [e18Upper_iff_quantitativeRoutes]
  constructor
  · rintro ⟨C,c,hC,hc,h⟩
    refine ⟨C,c,hC,hc,?_⟩
    intro α ha ha2
    obtain ⟨L,N,hL,hLC,hNC,solve⟩ := h α ha ha2
    refine ⟨L,N,hL,hLC,hNC,?_⟩
    intro n G hn host
    obtain ⟨P,hP,cut,route⟩ := solve n G hn host
    exact ⟨P,hP,cut,fun F J hb t R hr _ => route F J hb t R hr⟩
  · rintro ⟨C,c,hC,hc,h⟩
    let d := min c (1/10000000)
    have dpos : 0 < d := lt_min hc (by norm_num)
    have dc : d ≤ c := min_le_left _ _
    refine ⟨max C 10000001,d,hC.trans_le (le_max_left _ _),dpos,?_⟩
    intro α ha ha2
    have ha1 : α ≤ 1 := by linarith only [ha2]
    have a6 := pow_pos ha 6
    let K := ⌈10000000/α^6⌉₊
    have lo : 10000000/α^6 ≤ (K:ℝ) := Nat.le_ceil _
    have cost : (K:ℝ)*α^6 ≤ 10000001 := by
      have up : (K:ℝ) < 10000000/α^6+1 := Nat.ceil_lt_add_one (by positivity)
      have eq : (10000000/α^6)*α^6 = 10000000 := div_mul_cancel₀ _ a6.ne'
      have one : α^6 ≤ 1 := pow_le_one₀ ha.le ha1
      nlinarith only [mul_le_mul_of_nonneg_right up.le a6.le,eq,one]
    obtain ⟨L,N,hL,hLC,hNC,solve⟩ := h α ha ha2
    let M := max L K
    have lm : L ≤ M := le_max_left _ _
    have km : (K:ℝ) ≤ (M:ℝ) := by exact_mod_cast (le_max_right L K)
    have mc : (M:ℝ)*α^6 ≤ max C 10000001 := by
      by_cases hle : L ≤ K
      · simpa only [M,max_eq_right hle] using cost.trans (le_max_right C 10000001)
      · simpa only [M,max_eq_left (le_of_not_ge hle)] using hLC.trans (le_max_left C 10000001)
    refine ⟨M,N,hL.trans lm,mc,hNC.trans (le_max_left _ _),?_⟩
    intro n G hn host
    obtain ⟨P,hP,cut,solveP⟩ := solve n G hn host
    refine ⟨P,hP,?_,?_⟩
    · intro x S
      dsimp only
      intro hS
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right dc ha.le) (Nat.cast_nonneg n)) (Nat.cast_nonneg _)) (cut x S hS)
    · have eps : d*α^3 ≤ α^3/10000000 := by
        have ds : d ≤ 1/10000000 := min_le_right _ _
        linarith only [mul_le_mul_of_nonneg_right ds (pow_nonneg ha.le 3)]
      apply (routesAt_iff_all_paths hP ha ha1 (hL.trans lm) eps (lo.trans km)).mpr
      intro F J hb t R hr paths
      obtain ⟨hj,j,hjbound,hcost⟩ := hb
      have weak := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dc (pow_nonneg ha.le 3))
        (Nat.cast_nonneg n (α:=ℝ))
      exact solveP F J ⟨hj,j,hjbound,hcost.trans weak⟩ t R (compatible_lower_order lm hr) paths

end
end DenseVTSpanning
