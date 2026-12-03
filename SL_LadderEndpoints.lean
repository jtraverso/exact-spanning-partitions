module

public import Mathlib

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

private theorem heavy_vertex {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    [Nonempty V] (F : Finset V) (hF : F.Nonempty) (N : I → Finset V)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ i, δ*(Fintype.card V : ℝ) ≤ ((F ∩ N i).card : ℝ)) :
    ∃ u ∈ F, δ*(∑ i, w i) ≤ ∑ i, if u ∈ N i then w i else 0 := by
  classical
  let f (v : V) := ∑ i, if v ∈ N i then w i else 0
  have heq (i : I) : (∑ u ∈ F, if u ∈ N i then w i else 0) = ((F ∩ N i).card : ℝ)*w i := by
    rw [← Finset.sum_filter]
    have e : F.filter (fun u => u ∈ N i) = F ∩ N i := by ext v; simp
    simp [e, nsmul_eq_mul]
  have le : (F.card : ℝ)*(δ*(∑ i, w i)) ≤ ∑ u ∈ F, f u := by
    dsimp [f]
    rw [Finset.sum_comm]
    calc
      _ ≤ (Fintype.card V : ℝ)*(δ*(∑ i, w i)) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_univ _)) (mul_nonneg hδ (Finset.sum_nonneg (fun i _ => hw i)))
      _ = ∑ i, (δ*(Fintype.card V : ℝ))*w i := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := Finset.sum_le_sum (fun i _ => (mul_le_mul_of_nonneg_right (h i) (hw i)).trans_eq (heq i).symm)
  by_contra! hbad
  have lt : (∑ u ∈ F, f u) < ∑ _u ∈ F, δ*(∑ i, w i) := Finset.sum_lt_sum
    (fun u hu => (hbad u hu).le) (hF.imp (fun u hu => ⟨hu,hbad u hu⟩))
  exact (not_lt_of_ge le) (by simpa [nsmul_eq_mul] using lt)

private theorem surviving_candidates {V : Type*} [Fintype V] [DecidableEq V]
    (N W : Finset V) (D : ℝ) (h : D + W.card ≤ N.card) :
    D ≤ (((Finset.univ \ W) ∩ N).card : ℝ) := by
  have hs : N ⊆ ((Finset.univ \ W) ∩ N) ∪ W := by
    intro x hx
    by_cases hw : x ∈ W
    · exact Finset.mem_union_right _ hw
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨by simp [hw],hx⟩)
  have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hhr : (N.card : ℝ) ≤ (((Finset.univ \ W) ∩ N).card : ℝ) + W.card := by exact_mod_cast hh
  linarith

def ladderEndpoints {V : Type*} (L : List (V × V)) : List V :=
  L.flatMap (fun z => [z.1,z.2])

def ladderHits {V : Type*} (R : V → V → Prop) (L : List (V × V)) (z : V × V) : ℕ :=
  match L with
  | [] => 0
  | p :: t => (if R p.1 z.1 ∧ R z.2 p.2 then 1 else 0) + ladderHits R t z

/-- Two successive weighted averages choose all endpoint pairs without reuse.
Every ordered pair has at least q compatible ladder pairs. -/
theorem disjoint_compatible_ladder_endpoints {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Prop) (P q : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hIn : ∀ x, δ*(Fintype.card V : ℝ) + 2*P ≤ ((Finset.univ.filter (fun u => R u x)).card : ℝ))
    (hOut : ∀ y, δ*(Fintype.card V : ℝ) + 2*P ≤ ((Finset.univ.filter (R y)).card : ℝ))
    (hscale : (Fintype.card V : ℝ)^2*(1-δ^2/2)^P < (1/2 : ℝ)^q) :
    ∃ L : List (V × V), L.length = P ∧ (ladderEndpoints L).Nodup ∧ ∀ z, q ≤ ladderHits R L z := by
  classical
  let m : ℝ := Fintype.card V
  let ρ : ℝ := 1-δ^2/2
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hρ : 0 ≤ ρ := by dsimp [ρ]; nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
  let w (L : List (V × V)) (z : V × V) := (1/2 : ℝ) ^ ladderHits R L z
  let pot (L : List (V × V)) := ∑ z : V × V, w L z
  have step (j : ℕ) (hj : j ≤ P) : ∃ L : List (V × V), L.length=j ∧
      (ladderEndpoints L).Nodup ∧ pot L ≤ m^2*ρ^j := by
    induction j with
    | zero =>
      refine ⟨[],rfl,by simp [ladderEndpoints],?_⟩
      simp [pot,w,ladderHits,m,pow_two]
    | succ j ih =>
      obtain ⟨L,hlen,hnd,hpot⟩ := ih (by omega)
      let W := (ladderEndpoints L).toFinset
      have hlen' (K : List (V × V)) : (ladderEndpoints K).length = 2*K.length := by
        induction K with
        | nil => rfl
        | cons p t hi =>
          change (p.1 :: p.2 :: ladderEndpoints t).length = 2*(t.length+1)
          simp only [List.length_cons]; omega
      have hsize : W.card = 2*j := by simpa [W, List.toFinset_card_of_nodup hnd, hlen' L, hlen]
      let D (z : V × V) := Finset.univ.filter (fun u => R u z.1)
      let E (z : V × V) := Finset.univ.filter (R z.2)
      have fresh (B : Finset V) (hB : B.card ≤ 2*P) (N : Finset V) (hN : δ*m + 2*P ≤ N.card) :
          δ*m ≤ (((Finset.univ \ B) ∩ N).card : ℝ) := by
        apply surviving_candidates
        have hb : (B.card : ℝ) ≤ 2*(P:ℝ) := by exact_mod_cast hB
        linarith
      have ne (B : Finset V) (hB : B.card ≤ 2*P) : (Finset.univ \ B).Nonempty := by
        let v := Classical.choice (inferInstance : Nonempty V)
        have l := fresh B hB (E (v,v)) (hOut v)
        have hp := (mul_pos hδ hm).trans_le l
        obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp)
        exact ⟨a,(Finset.mem_inter.mp ha).1⟩
      have hW : W.card ≤ 2*P := by omega
      have hw (z : V × V) : 0 ≤ w L z := by dsimp [w]; positivity
      obtain ⟨u,hu,hcovU⟩ := heavy_vertex (Finset.univ \ W) (ne W hW) D (w L) hw δ hδ.le
        (fun z => fresh W hW _ (hIn z.1))
      let B := insert u W
      have hB : B.card ≤ 2*P := by have h := Finset.card_insert_le u W; dsimp [B]; omega
      let wu (z : V × V) := if u ∈ D z then w L z else 0
      obtain ⟨v,hv,hcovV⟩ := heavy_vertex (Finset.univ \ B) (ne B hB) E wu
        (fun z => by dsimp [wu]; split_ifs <;> positivity) δ hδ.le (fun z => fresh B hB _ (hOut z.2))
      let hit (z : V × V) := R u z.1 ∧ R z.2 v
      have hmc : δ^2*pot L ≤ ∑ z, if hit z then w L z else 0 := by
        calc
          _ = δ*(δ*pot L) := by ring
          _ ≤ δ*∑ z, wu z := mul_le_mul_of_nonneg_left hcovU hδ.le
          _ ≤ ∑ z, if v ∈ E z then wu z else 0 := hcovV
          _ = _ := Finset.sum_congr rfl (fun z _ => by
            by_cases h : R u z.1 <;> by_cases k : R z.2 v <;> simp [E,D,wu,hit,h,k])
      have sumEq : pot ((u,v)::L) = pot L - (∑ z, if hit z then w L z else 0)/2 := by
        change (∑ z, w ((u,v)::L) z) = (∑ z, w L z) - _
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : R u z.1 ∧ R z.2 v <;> simp [w,ladderHits,hit,h,pow_add] <;> ring
      have hu' : u ∉ ladderEndpoints L := by simpa [W] using (Finset.mem_sdiff.mp hu).2
      have hv' : v ≠ u ∧ v ∉ ladderEndpoints L := by simpa [B,W] using (Finset.mem_sdiff.mp hv).2
      refine ⟨(u,v)::L, by simp [hlen], ?_, ?_⟩
      · change (u :: v :: ladderEndpoints L).Nodup
        simpa [hu',hv'.2,hv'.1.symm,hnd]
      · rw [sumEq,pow_succ ρ j]
        calc
          _ ≤ pot L*ρ := by dsimp [ρ]; linarith only [hmc]
          _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpot hρ
  obtain ⟨L,hl,hd,hp⟩ := step P le_rfl
  refine ⟨L,hl,hd,?_⟩
  intro z
  by_contra! hf
  have hle : w L z ≤ pot L := Finset.single_le_sum (fun a _ => by dsimp [w]; positivity) (Finset.mem_univ z)
  have hlow : ((1/2:ℝ)^q) ≤ w L z :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hf.le
  exact (not_lt_of_ge (hlow.trans (hle.trans hp))) hscale

/-- The potential budget follows from an explicit logarithmic number of pairs,
using only the ambient semidegrees and a bound on the number of used ends. -/
theorem ladder_endpoints_of_semidegree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Prop) (P q : ℕ) (γ : ℝ) (hg : 0 < γ) (hg1 : γ ≤ 1)
    (hIn : ∀ x, γ*(Fintype.card V : ℝ) ≤ ((Finset.univ.filter (fun u => R u x)).card : ℝ))
    (hOut : ∀ y, γ*(Fintype.card V : ℝ) ≤ ((Finset.univ.filter (R y)).card : ℝ))
    (hroom : 4*(P:ℝ) ≤ γ*Fintype.card V)
    (hP : 2*Real.log (Fintype.card V : ℝ) + (q:ℝ)*Real.log 2 < (P:ℝ)*γ^2/8) :
    ∃ L : List (V × V), L.length = P ∧ (ladderEndpoints L).Nodup ∧ ∀ z, q ≤ ladderHits R L z := by
  let m : ℝ := Fintype.card V
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hD : γ/2*m + 2*(P:ℝ) ≤ γ*m := by
    change 4*(P:ℝ) ≤ γ*m at hroom
    linarith
  apply disjoint_compatible_ladder_endpoints R P q (γ/2) (half_pos hg) (by linarith)
    (fun x => hD.trans (hIn x)) (fun y => hD.trans (hOut y))
  let d := (γ/2)^2/2
  have hd : 0 ≤ 1-d := by dsimp [d]; nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hg1)]
  have h1 : 1-d ≤ Real.exp (-d) := by linarith only [Real.add_one_le_exp (-d)]
  have heq : Real.exp (Real.log m + Real.log m) = m^2 := by
    rw [Real.exp_add,Real.exp_log hm,pow_two]
  have hq : Real.exp (-Real.log 2) = (1/2:ℝ) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
  change m^2*(1-d)^P < (1/2:ℝ)^q
  calc
    _ ≤ m^2*(Real.exp (-d))^P := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h1 P) (sq_nonneg m)
    _ = Real.exp ((Real.log m + Real.log m) + (P:ℝ)*(-d)) := by
      rw [Real.exp_add (Real.log m + Real.log m),heq, Real.exp_nat_mul]
    _ < Real.exp ((q:ℝ)*(-Real.log 2)) := by
      apply Real.exp_lt_exp.mpr
      change 2*Real.log m + (q:ℝ)*Real.log 2 < (P:ℝ)*γ^2/8 at hP
      dsimp [d]; linarith only [hP]
    _ = _ := by rw [Real.exp_nat_mul,hq]

end
end DenseVTSpanning
