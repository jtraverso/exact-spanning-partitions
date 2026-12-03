module

public import SL_OrdinaryHostRouting
public import SL_StrongPartition
public import SL_QuantitativeReduction

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Routing on every paired strong partition at the uniform scale suffices
for all three frozen upper targets. The qualitative targets retain the
partition chosen at the declared density even when routing at density 1/2. -/
theorem upper_targets_of_paired_strong_routing {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (paired : ∀ {n d k L : ℕ} {G : SimpleGraph (V n)} {P : Partition n} {α ε : ℝ},
      Host α G → Admissible α G P → P.paired = true → StrongCoverCuts G P d →
      α*n ≤ d → 7*(d:ℝ)/8 ≤ k → k ≤ d → 0 < k → (∀ u, CoreDegree G P u = k) →
      0 < α → α ≤ 1/2 → ε ≤ c*α^3 → 3 ≤ L →
      B/α^6 ≤ L → B/α^6 ≤ n → RoutesAt ε L G P) : E12d ∧ E17 ∧ E18Upper := by
  obtain ⟨A,_,ordinary⟩ := ordinary_host_routes_at
  let M := max 3 (max A B)
  let e := min c (1/8000000000000)
  have M3 : (3:ℝ) ≤ M := le_max_left _ _
  have M0 : 0 < M := hB.trans_le ((le_max_right A B).trans (le_max_right 3 _))
  have e0 : 0 < e := lt_min hc (by norm_num)
  have e1 : e ≤ 1/8000000000000 := min_le_right _ _
  have ec : e ≤ c := min_le_left _ _
  have ecut : e ≤ 1/80 := e1.trans (by norm_num)
  have atDensity (α : ℝ) (ha : 0 < α) (ha2 : α ≤ 1/2) :
      ∃ L : ℕ, 3 ≤ L ∧ (L:ℝ)*α^6 ≤ M+1 ∧
        ∀ {β : ℝ}, α ≤ β → ∀ (n : ℕ) (G : SimpleGraph (V n)), L ≤ n → Host β G →
          ∃ P : Partition n, Admissible β G P ∧ TruncatedCuts β e G P ∧
            RoutesAt (e*α^3) L G P := by
    have ha1 : α ≤ 1 := by linarith only [ha2]
    have pos := pow_pos ha 6
    have le1 : α^6 ≤ 1 := pow_le_one₀ ha.le ha1
    let L := ⌈M/α^6⌉₊
    have lo : M/α^6 ≤ (L:ℝ) := Nat.le_ceil _
    have cost : (L:ℝ)*α^6 ≤ M+1 := by
      have hi : (L:ℝ) < M/α^6+1 := Nat.ceil_lt_add_one (by positivity)
      have cancel := div_mul_cancel₀ M pos.ne'
      nlinarith only [mul_le_mul_of_nonneg_right hi.le pos.le,cancel,le1]
    have l3 : 3 ≤ L := by
      have small : (3:ℝ) ≤ M/α^6 := (le_div_iff₀ pos).mpr (by linarith only [M3,le1])
      exact_mod_cast small.trans lo
    have orderA : A/α^6 ≤ (L:ℝ) :=
      (div_le_div_of_nonneg_right ((le_max_left A B).trans (le_max_right 3 _)) pos.le).trans lo
    have orderB : B/α^6 ≤ (L:ℝ) :=
      (div_le_div_of_nonneg_right ((le_max_right A B).trans (le_max_right 3 _)) pos.le).trans lo
    refine ⟨L,l3,cost,?_⟩
    intro β hαβ n G hn host
    have hβ : 0 < β := ha.trans_le hαβ
    have npos : 0 < n := by omega
    obtain ⟨d,P,k,deg,adm,cut,h78,kd,kdeg,_,str⟩ :=
      host_strong_invariant_partition host hβ npos
    have dn : α*(n:ℝ) ≤ β*n := mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg n)
    have host' : Host α G := ⟨host.1,host.2.1,fun v => dn.trans (host.2.2 v)⟩
    have adm' : Admissible α G P := by
      obtain ⟨rpos,rbound,sur,inv,bal,⟨k',kpos,hk',kdeg'⟩,conn⟩ := adm
      exact ⟨rpos,(mul_le_mul_of_nonneg_left hαβ (Nat.cast_nonneg P.r)).trans rbound,
        sur,inv,bal,⟨k',kpos,(div_le_div_of_nonneg_right dn (by norm_num)).trans hk',kdeg'⟩,conn⟩
    let u : V n := ⟨0,npos⟩
    have had : α*n ≤ d := by simpa only [deg u] using host'.2.2 u
    have hk : 0 < k := Nat.cast_pos.mp (show (0:ℝ) < k by
      linarith only [h78,had,mul_pos ha (Nat.cast_pos.mpr npos : (0:ℝ) < n)])
    refine ⟨P,adm,?_,?_⟩
    · intro v S
      dsimp only
      intro hS
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ecut hβ.le) (Nat.cast_nonneg n)) (Nat.cast_nonneg _)) (cut v S hS)
    · have hn' : (L:ℝ) ≤ n := Nat.cast_le.mpr hn
      cases hp : P.paired with
      | false =>
        have he : e*α^3 ≤ α^3/8000000000000 := by
          linarith only [mul_le_mul_of_nonneg_right e1 (pow_nonneg ha.le 3)]
        exact ordinary host' adm' hp str had h78 kd hk kdeg ha ha1 he l3 orderA (orderA.trans hn')
      | true =>
        exact paired host' adm' hp str had h78 kd hk kdeg ha ha2
          (mul_le_mul_of_nonneg_right ec (pow_nonneg ha.le 3)) l3 orderB (orderB.trans hn')
  have paths : E12d := by
    intro α ha
    let a := min α (1/2 : ℝ)
    have apos : 0 < a := lt_min ha (by norm_num)
    obtain ⟨L,l3,_,solve⟩ := atDensity a apos (min_le_right _ _)
    refine ⟨e*a^3,L,L,mul_pos e0 (pow_pos apos 3),l3,?_⟩
    intro n G hn host
    obtain ⟨P,adm,_,route⟩ := solve (min_le_left α (1/2)) n G hn host
    exact ⟨P,adm,route⟩
  refine ⟨paths,e17_of_e12d paths,e18Upper_iff_quantitativeRoutes.mpr ?_⟩
  refine ⟨M+1,e,by linarith only [M0],e0,?_⟩
  intro α ha ha2
  obtain ⟨L,l3,cost,solve⟩ := atDensity α ha ha2
  exact ⟨L,L,l3,cost,cost,solve (le_refl α)⟩

end
end DenseVTSpanning
