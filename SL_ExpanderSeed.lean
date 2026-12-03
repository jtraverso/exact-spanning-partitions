module

public import Mathlib

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [DecidableEq V]

def seedIndicator (G : SimpleGraph V) (u v : V) : ℝ :=
  if G.Adj u v then 1 else 0

/-- Number of neighbours of u lying in S. -/
def seedDegree (G : SimpleGraph V) (S : Finset V) (u : V) : ℝ :=
  ∑ v ∈ S, seedIndicator G u v

/-- Directed incidence count. On a single set this counts each edge twice;
on opposite sides of a cut it counts each crossing edge once. -/
def seedMass (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  ∑ u ∈ S, seedDegree G T u

theorem seedDegree_eq_card (G : SimpleGraph V) (S : Finset V) (u : V) :
    seedDegree G S u = ((S.filter (G.Adj u)).card : ℝ) := by
  classical
  unfold seedDegree seedIndicator
  rw [← Finset.sum_filter]
  simp

theorem seedMass_eq_card (G : SimpleGraph V) (S T : Finset V) :
    seedMass G S T = (((S.product T).filter (fun uv => G.Adj uv.1 uv.2)).card : ℝ) := by
  classical
  calc
    _ = ∑ uv ∈ S.product T, seedIndicator G uv.1 uv.2 := by
      exact (Finset.sum_product S T (fun uv : V × V => seedIndicator G uv.1 uv.2)).symm
    _ = _ := by unfold seedIndicator; rw [← Finset.sum_filter]; simp

private theorem seedMass_symm (G : SimpleGraph V) (S T : Finset V) :
    seedMass G S T = seedMass G T S := by
  unfold seedMass seedDegree
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  unfold seedIndicator
  rw [G.adj_comm u v]

/-- The smaller-side seed estimate applies to either orientation of a
bipartition of the seed. -/
theorem seed_cut_bipartition (G : SimpleGraph V) (U : Finset V) (d : ℝ)
    (hcut : ∀ S ⊆ U, 2*S.card ≤ U.card →
      min (d*S.card/10) ((1/8:ℝ)*d^2/10) ≤ seedMass G S (U \ S))
    (A B : Finset V) (hab : A ∪ B = U) (hdis : Disjoint A B) :
    min (d*((min A.card B.card : ℕ):ℝ)/10) (d^2/80) ≤ seedMass G A B := by
  classical
  have hAc : A ⊆ U := hab ▸ Finset.subset_union_left
  have hBc : B ⊆ U := hab ▸ Finset.subset_union_right
  have hc : U.card = A.card + B.card := hab ▸ Finset.card_union_of_disjoint hdis
  have hBA : U \ A = B := by
    rw [← hab]
    apply Finset.ext
    intro x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hn⟩
      exact hx.resolve_left hn
    · intro hx
      exact ⟨Or.inr hx, fun ha => Finset.disjoint_left.mp hdis ha hx⟩
  have hAB : U \ B = A := by
    rw [← hab]
    apply Finset.ext
    intro x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hn⟩
      exact hx.resolve_right hn
    · intro hx
      exact ⟨Or.inl hx, Finset.disjoint_left.mp hdis hx⟩
  have hscale : (1/8:ℝ)*d^2/10 = d^2/80 := by ring
  by_cases hs : A.card ≤ B.card
  · simpa only [min_eq_left hs, hBA, hscale] using hcut A hAc (by omega)
  · have hle : B.card ≤ A.card := by omega
    have h := hcut B hBc (by omega)
    rw [hAB, hscale, seedMass_symm G B A] at h
    simpa only [min_eq_right hle] using h

private theorem seedMass_split_right (G : SimpleGraph V) (X : Finset V)
    {S A : Finset V} (h : S ⊆ A) :
    seedMass G X (A \ S) + seedMass G X S = seedMass G X A := by
  rw [seedMass_symm G X (A \ S), seedMass_symm G X S, seedMass_symm G X A]
  exact Finset.sum_sdiff h

private theorem seedMass_bisect (G : SimpleGraph V) {S A : Finset V} (h : S ⊆ A) :
    seedMass G A A = seedMass G S S + seedMass G (A \ S) (A \ S) +
      2 * seedMass G S (A \ S) := by
  have hrow : seedMass G (A \ S) A + seedMass G S A = seedMass G A A := Finset.sum_sdiff h
  linarith only [hrow, seedMass_split_right G S h, seedMass_split_right G (A \ S) h,
    seedMass_symm G (A \ S) S]

private theorem seedDegree_le_size (G : SimpleGraph V) (A : Finset V) (u : V) :
    seedDegree G A u ≤ A.card := by
  rw [seedDegree_eq_card]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset (G.Adj u) A)

private theorem seedDegree_le_size_sub_one (G : SimpleGraph V) (A : Finset V)
    (u : V) (hu : u ∈ A) : seedDegree G A u ≤ (A.card : ℝ) - 1 := by
  classical
  have hsub : A.filter (G.Adj u) ⊆ A.erase u := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact G.loopless.irrefl _ (Finset.mem_filter.mp hv).2,
      (Finset.mem_filter.mp hv).1⟩
  have h : ((A.filter (G.Adj u)).card : ℝ) ≤ (A.erase u).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hc : ((A.erase u).card : ℝ) + 1 = A.card := by
    exact_mod_cast Finset.card_erase_add_one hu
  rw [seedDegree_eq_card]
  linarith

private theorem seedMass_le_square (G : SimpleGraph V) (S : Finset V) :
    seedMass G S S ≤ (S.card : ℝ) * S.card := by
  calc
    _ ≤ ∑ _u ∈ S, (S.card : ℝ) := Finset.sum_le_sum (fun u _ => seedDegree_le_size G S u)
    _ = _ := by simp [nsmul_eq_mul]

private theorem seedMass_erase (G : SimpleGraph V) {A : Finset V} {u : V} (hu : u ∈ A) :
    seedMass G (A.erase u) (A.erase u) + 2 * seedDegree G A u = seedMass G A A := by
  have hsub : {u} ⊆ A := Finset.singleton_subset_iff.mpr hu
  have h := seedMass_bisect G hsub
  have hd : seedDegree G (A \ {u}) u + seedDegree G {u} u = seedDegree G A u := Finset.sum_sdiff hsub
  have h0 : seedDegree G {u} u = 0 := by simp [seedDegree, seedIndicator]
  have singleton (Y : Finset V) : seedMass G {u} Y = seedDegree G Y u := by simp [seedMass]
  rw [singleton, singleton, h0] at h
  rw [h0,add_zero] at hd
  rw [hd, Finset.sdiff_singleton_eq_erase] at h
  linarith

/-- The induced expander seed of Christoph–Hunter–Sudakov, Proposition 5.3.
The input d can be any positive lower bound on the mean degree. -/
theorem exists_induced_expander_seed [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) (hεmax : ε ≤ 1/4)
    (hmean : d * Fintype.card V ≤ seedMass G Finset.univ Finset.univ) :
    ∃ A : Finset V, 2*d/5 ≤ A.card ∧
      (1-ε)*d*A.card ≤ seedMass G A A ∧
      (∀ u ∈ A, d/2 < seedDegree G A u) ∧
      ∀ S ⊆ A, 2*S.card ≤ A.card →
        min (d*S.card/10) (ε*d^2/10) ≤ seedMass G S (A \ S) := by
  classical
  let Good (A : Finset V) := 2*d/5 ≤ A.card ∧
    d*A.card - 2*ε*d^2/5 ≤ seedMass G A A
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmax : d ≤ Fintype.card V := by
    apply le_of_mul_le_mul_right _ hn
    exact hmean.trans (by simpa using seedMass_le_square G Finset.univ)
  have he : 0 ≤ ε*d^2 := mul_nonneg hε.le (sq_nonneg d)
  have hall : Good Finset.univ := by
    simp only [Good, Finset.card_univ]
    constructor <;> linarith
  let Q (k : ℕ) := ∃ B : Finset V, B.card = k ∧ Good B
  have hex : ∃ k, Q k := ⟨_, Finset.univ, rfl, hall⟩
  obtain ⟨A, hcard, hsize, hdense⟩ := Nat.find_spec hex
  have hmin (B : Finset V) (hB : B.card < A.card) (hlarge : 2*d/5 ≤ B.card) :
      seedMass G B B < d*B.card - 2*ε*d^2/5 := by
    by_contra! hbad
    exact Nat.find_min hex (hB.trans_le hcard.le) ⟨B, rfl, hlarge, hbad⟩
  have havg : (1-ε)*d*A.card ≤ seedMass G A A := by
    nlinarith only [hdense, mul_le_mul_of_nonneg_left hsize (mul_nonneg hε.le hd.le)]
  have hApos : (0 : ℝ) < A.card := by linarith
  have hcap : seedMass G A A ≤ (A.card : ℝ) * (A.card-1) := by
    calc
      _ ≤ ∑ _u ∈ A, ((A.card : ℝ)-1) :=
        Finset.sum_le_sum (fun u hu => seedDegree_le_size_sub_one G A u hu)
      _ = _ := by simp [nsmul_eq_mul, mul_sub]
  have hstep : (1-ε)*d ≤ (A.card : ℝ)-1 := by
    apply le_of_mul_le_mul_right _ hApos
    nlinarith only [havg,hcap]
  have her : 2*d/5 ≤ (A.card : ℝ)-1 := by
    nlinarith only [hstep, mul_le_mul_of_nonneg_right hεmax hd.le,hd.le]
  have hdeg (u : V) (hu : u ∈ A) : d/2 < seedDegree G A u := by
    have hc := Finset.card_erase_add_one hu
    have hcR : ((A.erase u).card : ℝ) + 1 = A.card := by exact_mod_cast hc
    have hlt := hmin (A.erase u) (by omega) (by linarith)
    nlinarith only [hdense, hlt, seedMass_erase G hu,
      congrArg (fun x : ℝ => d*x) hcR]
  refine ⟨A, hsize, havg, hdeg, ?_⟩
  intro S hSA hhalf
  let T := A \ S
  have htot : T.card + S.card = A.card := Finset.card_sdiff_add_card_eq_card hSA
  have htotR : (T.card : ℝ) + S.card = A.card := by exact_mod_cast htot
  by_cases hsmall : (S.card : ℝ) < 2*d/5
  · apply (min_le_left _ _).trans
    have hrows : (S.card : ℝ) * (d/2) ≤ seedMass G S A := by
      calc
        _ = ∑ _u ∈ S, d/2 := by simp [nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun u hu => (hdeg u (hSA hu)).le)
    have hm := seedMass_split_right G S hSA
    nlinarith only [hrows, hm, seedMass_le_square G S,
      mul_le_mul_of_nonneg_left hsmall.le (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  · apply (min_le_right _ _).trans
    have hlarge := le_of_not_gt hsmall
    have hSposR : (0 : ℝ) < S.card := by linarith
    have hSpos : 0 < S.card := by exact_mod_cast hSposR
    have hST : S.card ≤ T.card := by omega
    have hSTr : (S.card : ℝ) ≤ T.card := by exact_mod_cast hST
    have hSl := hmin S (by omega) hlarge
    have hTl := hmin T (by omega) (hlarge.trans hSTr)
    have hparts : seedMass G A A = seedMass G S S + seedMass G T T + 2*seedMass G S T :=
      seedMass_bisect G hSA
    change _ ≤ seedMass G S T
    nlinarith only [hSl, hTl, hparts, hdense, he, congrArg (fun x : ℝ => d*x) htotR]

end
end DenseVTSpanning
