module

public import SL_PairedRequestCharges
public import SL_PairedVisitAnchorBudget
public import SL_PhysicalSheetScale

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- On a preselected paired strong partition, the component loads of the
same connector family pay for terminal-incident pairs, signed singletons,
balanced leftovers, faults and the matching split. -/
theorem paired_host_visit_bounds {n t d k L : ℕ} {α ε : ℝ} {G J : SimpleGraph (V n)}
    {P : Partition n} {R : Request n t} {F : Finset (V n)}
    (hG : Host α G) (hP : Admissible α G P) (hR : Compatible G F L R)
    (hb : Budget ε P G F J 0) (ha : 0 < α) (ha1 : α ≤ 1) (he : ε ≤ α^3/10^30)
    (order : 10^30/α^6 ≤ (L:ℝ)) (hn : 10^30/α^6 ≤ (n:ℝ))
    (had : α*n ≤ d) (h78 : 7*(d:ℝ)/8 ≤ k) (hk : 0 < k) (hd : ∀ u, CoreDegree G P u = k)
    (h : Fin t → Fin P.r → ℤ) (z : Fin t → PhysicalConnectorType G P → ℕ)
    (out : PhysicalConnectorCopies G P z × Bool ↪ V n)
    (loads : PairedRequestVisitLoads F R h z out) (s leftover : Fin t → Fin P.r → ℕ)
    (share : ∀ i b, (R.order i:ℝ)/(16*P.r) ≤ s i b)
    (rem : ∀ i b, (leftover i b:ℝ) ≤ (F.card:ℝ)*R.order i/(n-F.card:ℕ)+1)
    (v : V n × Bool) (b : Fin P.r) :
    let m := (physicalSheet P v true).card
    let x := (k:ℝ)/m
    let c := ε*n-(F.card:ℝ)
    let T := componentBlockTerminals z out R
    7*α*P.r/8 ≤ x ∧ 0 ≤ c ∧
      2*(∑ i, ((T i b).card:ℝ)) + 2*F.card + ((t:ℝ)+4*F.card+2) + c+1 ≤ x^2*m/10^12 ∧
      ∀ i, let a := 2*(((T i b).card:ℝ)+leftover i b)+(∑ j, (|h i j|:ℝ))
        a ≤ (narrowSampleGain x/2)^2*(s i b)/128 ∧
          (s i b:ℝ)+a ≤ (1+narrowSampleGain x/8)*(s i b) := by
  classical
  intro m x c T
  obtain ⟨cap,_,near,norm,htotal,_,term⟩ := loads
  have hm : (0:ℝ) < m := by
    have hkm := physical_sheet_size_bounds P hG hP hk hd v
    have hpos : 0 < n := (Nat.zero_le _).trans_lt v.1.isLt
    apply Nat.cast_pos.mpr
    by_contra! bad
    have zero : m=0 := Nat.eq_zero_of_le_zero bad
    change _ ∧ n ≤ 2*(P.r*m) at hkm
    rw [zero] at hkm
    simp at hkm
    omega
  obtain ⟨upper,lower⟩ := physical_sheet_size_bounds P hG hP hk hd v
  have geo1 : (P.r:ℝ)*m ≤ n := by exact_mod_cast upper
  have geo2 : (n:ℝ) ≤ 2*(P.r:ℝ)*m := by simpa only [mul_assoc] using
    (show (n:ℝ) ≤ 2*((P.r:ℝ)*m) by exact_mod_cast lower)
  have density : 7*α*P.r/8 ≤ x := (le_div_iff₀ hm).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left geo1 ha.le,had,h78])
  have maxdensity : x ≤ 1 := by
    apply (div_le_one hm).mpr
    have h1 := physical_sheet_degrees P hd v false
    have hpos : (physicalSheet P v false).Nonempty := Finset.card_pos.mp
      ((physical_sheet_card_eq P hk hd v).symm ▸ Nat.cast_pos.mp hm)
    obtain ⟨u,hu⟩ := hpos
    exact Nat.cast_le.mpr ((h1 u hu).symm.trans_le (Finset.card_filter_le _ _))
  obtain ⟨j,_,totalCost⟩ := hb.2
  have fcost : (F.card:ℝ) ≤ ε*n := le_trans (by
    exact_mod_cast (show F.card ≤ F.card+0+j+_ by omega)) totalCost
  have hnpos : (0:ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) v.1.isLt)
  have εpos : 0 ≤ ε := by
    by_contra! neg
    linarith only [fcost,mul_neg_of_neg_of_pos neg hnpos,Nat.cast_nonneg F.card (α:=ℝ)]
  have a3 := pow_nonneg ha.le 3
  have smallpow : α^6 ≤ α^3 := by
    have one : α^3 ≤ 1 := pow_le_one₀ ha.le ha1
    nlinarith only [mul_le_mul_of_nonneg_right one a3]
  have hr : (1:ℝ) ≤ P.r := by exact_mod_cast hP.1
  have ordsum := hR.2.2.1
  have count : (t:ℝ)*L ≤ n := by
    have hnat := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t))) (fun i _ => hR.2.1 i)
    have hsum : t*L ≤ ∑ i, R.order i := by simpa [nsmul_eq_mul] using hnat
    exact_mod_cast (show t*L ≤ n by omega)
  let u := α^3*(n:ℝ)/10^30
  have tu : (t:ℝ) ≤ u := by
    dsimp only [u]
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos ha 6)).mp order)
      (Nat.cast_nonneg t (α:=ℝ)),mul_le_mul_of_nonneg_right count (pow_nonneg ha.le 6),
      mul_le_mul_of_nonneg_right smallpow hnpos.le]
  have unit : 1 ≤ u := by
    dsimp only [u]
    nlinarith only [(div_le_iff₀ (pow_pos ha 6)).mp hn,mul_le_mul_of_nonneg_right smallpow hnpos.le]
  have cost_bound := mul_le_mul_of_nonneg_right he hnpos.le
  have fu : (F.card:ℝ) ≤ u := by
    dsimp only [u]
    linarith only [fcost,cost_bound]
  have cu : c ≤ u := by
    dsimp only [c,u]
    have nonnegF : (0:ℝ) ≤ F.card := Nat.cast_nonneg _
    linarith only [cost_bound,nonnegF]
  have total : (∑ i, ∑ j, (|h i j|:ℝ)) ≤ (t:ℝ)+4*F.card+2 := by exact_mod_cast htotal
  have localTerm (i) : ((T i b).card:ℝ) ≤ 8*(P.r:ℝ)*(12*(∑ j, (|h i j|:ℝ))+13)+4 := by
    exact_mod_cast term i b
  have sumT : (∑ i, ((T i b).card:ℝ)) ≤
      8*(P.r:ℝ)*(12*(∑ i, ∑ j, (|h i j|:ℝ))+13*t)+4*t := by
    apply (Finset.sum_le_sum (fun i _ => localTerm i)).trans_eq
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  have whole : (∑ i, ((T i b).card:ℝ)) ≤ 1000*(P.r:ℝ)*u := by
    have hr0 := Nat.cast_nonneg P.r (α:=ℝ)
    have total' : (∑ i, ∑ j, (|h i j|:ℝ)) ≤ 7*u := by linarith only [total,tu,fu,unit]
    nlinarith only [sumT,mul_le_mul_of_nonneg_left total' hr0,mul_le_mul_of_nonneg_left tu hr0,
      mul_le_mul_of_nonneg_right hr (unit.trans' (by norm_num : (0:ℝ) ≤ 1)),tu]
  have geo : α^3*P.r*n ≤ 4*x^2*m := by
    have less : α^3 ≤ α^2 := by nlinarith only [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr ha1)]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) density 2) hm.le,
      mul_le_mul_of_nonneg_left geo2 (show 0 ≤ α^3*(P.r:ℝ) by positivity),
      mul_le_mul_of_nonneg_right less (show 0 ≤ (P.r:ℝ)^2*m by positivity),
      mul_nonneg (sq_nonneg (α*(P.r:ℝ))) hm.le]
  refine ⟨density,sub_nonneg.mpr fcost,?_,?_⟩
  · have ur := mul_le_mul_of_nonneg_right hr (le_trans (by norm_num : (0:ℝ) ≤ 1) unit)
    dsimp only [u] at whole tu fu cu unit ur
    nlinarith only [whole,tu,fu,cu,unit,ur,geo,mul_nonneg (sq_nonneg x) hm.le]
  intro i
  have survN : n-F.card = ∑ j, R.order j := by omega
  have part : R.order i ≤ n-F.card := (Finset.single_le_sum
    (fun j _ => Nat.zero_le (R.order j)) (Finset.mem_univ i)).trans_eq survN.symm
  have ell := order.trans (Nat.cast_le.mpr (hR.2.1 i))
  have Epos : (0:ℝ) < (n-F.card:ℕ) :=
    ((div_pos (by norm_num) (pow_pos ha 6)).trans_le ell).trans_le (Nat.cast_le.mpr part)
  have half : ε ≤ 1/2 := by
    have one : α^3 ≤ 1 := pow_le_one₀ ha.le ha1
    linarith only [he,one]
  have surv : (n:ℝ) ≤ 2*((n-F.card:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : F.card ≤ n)]
    nlinarith only [fcost,mul_le_mul_of_nonneg_right half hnpos.le]
  exact paired_visit_anchor_budget ha ha1 hr εpos he ell Epos surv (Nat.cast_le.mpr part) fcost
    (near i) (by exact_mod_cast norm i) (localTerm i) (rem i b)
    (by nlinarith only [density,mul_nonneg ha.le (Nat.cast_nonneg P.r (α:=ℝ))])
    maxdensity (share i b)

end
end DenseVTSpanning
