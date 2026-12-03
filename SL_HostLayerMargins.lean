module

public import SL_HostCoreRectangles
public import SL_PhysicalSheetScale
public import SL_PhysicalLossBudget

@[expose] public section
namespace DenseVTSpanning

/-- For a preselected host partition the same global cubic fault scale pays
the physical sheet loss at every anchor. The count of faulty vertices
cancels in the residual incident-edge allowance. -/
theorem host_sheet_loss_margin {n d k : ℕ} {α ε : ℝ} {G J : SimpleGraph (V n)}
    {P : Partition n} {F D : Finset (V n)} {extra : ℕ}
    (hG : Host α G) (hP : Admissible α G P) (ha : 0 < α) (ha1 : α ≤ 1)
    (had : α*n ≤ d) (h78 : 7*(d:ℝ)/8 ≤ k)
    (hk : 0 < k) (hdeg : ∀ u, CoreDegree G P u = k) (hbudget : Budget ε P G F J extra)
    (hε : ε ≤ α^3/800000) (hD : (D.card:ℝ)+1 ≤ α^3*P.r*n/800000)
    (x : V n × Bool) :
    let m := (physicalSheet P x true).card
    let c := ε*n-((F.card+extra : ℕ) : ℝ)
    0 ≤ c ∧ (F.card:ℝ)+D.card+c+1 ≤ ((k:ℝ)/m)^2*m/100000 := by
  intro m c
  obtain ⟨j,_,hj⟩ := budget_internal_degree_witness hbudget
  have hcz : 0 ≤ c := by dsimp only [c]; push_cast at hj ⊢; linarith only [hj,Nat.cast_nonneg j (α := ℝ)]
  obtain ⟨hsize,hlower⟩ := physical_sheet_size_bounds P hG hP hk hdeg x
  have hr : 1 ≤ P.r := hP.1
  have hlower' : n ≤ 2*P.r*m := by simpa only [Nat.mul_assoc] using hlower
  have hdenR : 7*α*P.r*m/8 ≤ (k:ℝ) := by
    have hco : (P.r:ℝ)*m ≤ n := by exact_mod_cast hsize
    nlinarith only [mul_le_mul_of_nonneg_left hco ha.le,had,h78]
  have hm : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
    simp [hm0] at hlower'
    omega
  have hden : 7*α*P.r/8 ≤ (k:ℝ)/m :=
    (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr (by linarith only [hdenR])
  refine ⟨hcz,global_budget_pays_physical_loss ha ha1 hm hlower' hden ?_⟩
  have hscale : α^3*(n:ℝ) ≤ α^3*P.r*n := by
    have hrR : (1:ℝ) ≤ P.r := by exact_mod_cast hr
    nlinarith only [mul_le_mul_of_nonneg_left hrR (show 0 ≤ α^3*(n:ℝ) by positivity)]
  dsimp only [c]
  push_cast
  linarith only [hD,mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n : (0:ℝ) ≤ n),hscale,
    Nat.cast_nonneg extra (α := ℝ)]

end DenseVTSpanning
