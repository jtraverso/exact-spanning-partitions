module

public import SL_VisitLoadBudget
public import SL_HostLayerMargins

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- With a tunable global fault and reservation constant, the same retained
host degree pays the physical sheet loss at any positive denominator K. -/
theorem host_sheet_reservation_loss {n d k : ℕ} {α ε K : ℝ} {G J : SimpleGraph (V n)}
    {P : Partition n} {F D : Finset (V n)} {extra : ℕ}
    (hG : Host α G) (hP : Admissible α G P) (ha : 0 < α) (ha1 : α ≤ 1) (hK : 0 < K)
    (had : α*n ≤ d) (h78 : 7*(d:ℝ)/8 ≤ k) (hk : 0 < k)
    (hdeg : ∀ u, CoreDegree G P u = k) (hb : Budget ε P G F J extra)
    (hε : ε ≤ α^3/(8*K)) (hD : (8*K)*((D.card:ℝ)+1) ≤ α^3*P.r*n)
    (z : V n × Bool) :
    let m := (physicalSheet P z true).card
    let c := ε*n-((F.card+extra : ℕ):ℝ)
    0 ≤ c ∧ (F.card:ℝ)+D.card+c+1 ≤ ((k:ℝ)/m)^2*m/K := by
  intro m c
  obtain ⟨j,_,hj⟩ := budget_internal_degree_witness hb
  have hc : 0 ≤ c := by
    dsimp only [c]
    push_cast at hj ⊢
    linarith only [hj,Nat.cast_nonneg j (α := ℝ)]
  obtain ⟨hupper,hlower⟩ := physical_sheet_size_bounds P hG hP hk hdeg z
  have lower : n ≤ 2*P.r*m := by simpa only [Nat.mul_assoc] using hlower
  have hm : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) z.1.isLt
    simp [hm0] at lower
    omega
  have upper : (P.r:ℝ)*m ≤ n := by exact_mod_cast hupper
  have hden : 7*α*P.r/8 ≤ (k:ℝ)/m := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left upper ha.le,had,h78]
  have geo : α^3*P.r*n ≤ 4*((k:ℝ)/m)^2*m := by
    have sq := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 7*α*P.r/8) hden 2)
      (Nat.cast_nonneg m (α := ℝ))
    have low : (n:ℝ) ≤ 2*(P.r:ℝ)*m := by exact_mod_cast lower
    have h32 : α^3 ≤ α^2 := by
      nlinarith only [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr ha1)]
    nlinarith only [sq,
      mul_le_mul_of_nonneg_left low (show 0 ≤ α^3*(P.r:ℝ) by positivity),
      mul_le_mul_of_nonneg_right h32 (show 0 ≤ (P.r:ℝ)^2*m by positivity),
      mul_nonneg (sq_nonneg (α*(P.r:ℝ))) (Nat.cast_nonneg m (α := ℝ))]
  have he := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hε)
    (Nat.cast_nonneg n (α := ℝ))
  have hr : (1:ℝ) ≤ P.r := by exact_mod_cast hP.1
  have expand := mul_le_mul_of_nonneg_left hr (show 0 ≤ α^3*(n:ℝ) by positivity)
  refine ⟨hc,(le_div_iff₀ hK).mpr ?_⟩
  dsimp only [c]
  push_cast
  nlinarith only [hD,he,expand,geo,mul_nonneg hK.le (Nat.cast_nonneg extra (α := ℝ))]

/-- For the actual union of the ordinary terminals in one block, remove
faults and terminals from its physical sheet B. The resulting missing-index
loss at scale (k/|B|)²|B|/K follows directly from all request orders,
terminal loads, and the host fault budget. -/
theorem ordinary_visit_free_pool_loss {n d k extra L : ℕ} {α ε K : ℝ}
    {G J : SimpleGraph (V n)} {P : Partition n} {F : Finset (V n)}
    {I : Type*} [Fintype I] (T : I → Finset (V n)) (ell : I → ℕ)
    (hG : Host α G) (hP : Admissible α G P) (ha : 0 < α) (ha1 : α ≤ 1) (hK : 0 < K)
    (had : α*n ≤ d) (h78 : 7*(d:ℝ)/8 ≤ k) (hk : 0 < k) (hdeg : ∀ u, CoreDegree G P u = k)
    (hb : Budget ε P G F J extra) (hε : ε ≤ α^3/(8*K))
    (hrows : ∀ i, L ≤ ell i) (htotal : ∑ i, ell i ≤ n)
    (hload : ∀ i, (T i).card ≤ 6*P.r+2)
    (hL : 128*K/α^6 ≤ L) (hn : 128*K/α^6 ≤ n) (z : V n × Bool) :
    let D := Finset.univ.biUnion T
    let B := physicalSheet P z true
    let m := B.card
    let c := ε*n-((F.card+extra:ℕ):ℝ)
    let S := B \ (F ∪ D)
    0 ≤ c ∧ (F.card:ℝ)+D.card+c+1 ≤ ((k:ℝ)/m)^2*m/K ∧
      ((m-S.card:ℕ):ℝ)+c+1 ≤ ((k:ℝ)/m)^2*m/K := by
  classical
  intro D B m c S
  have hconstant : 16*(8*K)/α^6 = 128*K/α^6 := by ring
  have charge := ordinary_block_anchor_reservation T ell n L P.r α (8*K) ha ha1
    (by positivity) hP.1 hrows htotal hload (by rwa [hconstant]) (by rwa [hconstant])
  obtain ⟨hc,loss⟩ := host_sheet_reservation_loss (D := D) hG hP ha ha1 hK had h78
    hk hdeg hb hε charge z
  change (F.card:ℝ)+D.card+c+1 ≤ ((k:ℝ)/m)^2*m/K at loss
  have missing : m-S.card ≤ F.card+D.card := by
    have hs := Finset.card_sdiff_add_card_inter B (F ∪ D)
    have hi := Finset.card_le_card (Finset.inter_subset_right : B ∩ (F ∪ D) ⊆ F ∪ D)
    have hu := Finset.card_union_le F D
    change B.card - (B \ (F ∪ D)).card ≤ F.card+D.card
    omega
  have missingR : ((m-S.card:ℕ):ℝ) ≤ (F.card:ℝ)+D.card := by exact_mod_cast missing
  exact ⟨hc,loss,by linarith only [loss,missingR]⟩

/-- The free-order column of the quota table counts exactly the unreserved
survivors once the disjoint physical terminal sets in a block are specified. -/
theorem ordinary_visit_free_pool_card {V I : Type*} [DecidableEq V] [Fintype I]
    (B F : Finset V) (T : I → Finset V) (sizes : I → ℕ)
    (live : ∀ i, T i ⊆ B \ F) (dis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (margin : (∑ i, sizes i) + (∑ i, (T i).card) + (F ∩ B).card = B.card) :
    ∑ i, sizes i = (B \ (F ∪ Finset.univ.biUnion T)).card := by
  classical
  let D := Finset.univ.biUnion T
  have included : D ⊆ B \ F := by
    intro v hv
    obtain ⟨i,_,hv⟩ := Finset.mem_biUnion.mp hv
    exact live i hv
  have cardD : D.card = ∑ i, (T i).card := by
    apply Finset.card_biUnion
    intro i _ j _ hij
    exact dis i j hij
  have separate : Disjoint (F ∩ B) D := by
    apply Finset.disjoint_left.mpr
    intro v hfb hv
    exact (Finset.mem_sdiff.mp (included hv)).2 (Finset.mem_inter.mp hfb).1
  have inter : B ∩ (F ∪ D) = (F ∩ B) ∪ D := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hB,hF|hD⟩
      · exact Or.inl ⟨hF,hB⟩
      · exact Or.inr hD
    · rintro (⟨hF,hB⟩|hD)
      · exact ⟨hB,Or.inl hF⟩
      · exact ⟨(Finset.mem_sdiff.mp (included hD)).1,Or.inr hD⟩
  have partition := Finset.card_sdiff_add_card_inter B (F ∪ D)
  rw [inter,Finset.card_union_of_disjoint separate,cardD] at partition
  change ∑ i, sizes i = (B \ (F ∪ D)).card
  omega

end
end DenseVTSpanning
