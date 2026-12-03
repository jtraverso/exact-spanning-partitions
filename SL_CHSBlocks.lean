module

public import SL_AtomConnectivity
public import SL_SeparatorTransport
public import SL_OrbitCopies
public import SL_CoverHost

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

private theorem retained_mean_bound (H : SimpleGraph X) (U : Finset X)
    {d : ℝ} {k : ℕ} (hu : 0 < (U.card : ℝ))
    (havg : (1-1/8 : ℝ)*d*U.card ≤ seedMass H U U)
    (hk : (∑ x ∈ U, (U.filter (H.Adj x)).card) ≤ U.card*k) :
    7*d/8 ≤ k := by
  have he : seedMass H U U = ((∑ x ∈ U, (U.filter (H.Adj x)).card : ℕ) : ℝ) := by
    simp only [seedMass, seedDegree_eq_card, Nat.cast_sum]
  have hkn : ((∑ x ∈ U, (U.filter (H.Adj x)).card : ℕ) : ℝ) ≤ (U.card : ℝ)*k := by
    exact_mod_cast hk
  rw [he] at havg
  apply le_of_mul_le_mul_right _ hu
  linarith only [havg,hkn,mul_comm (U.card : ℝ) (k : ℝ)]

/-- CHS Lemma 5.1 at ε=1/8, with invariant numerical block labels,
uniform internal degree and the physical cut incidence count. -/
theorem chs_labels_of_transitive_regular (H : SimpleGraph X) (d : ℕ)
    (hd : 0 < d) (hTrans : ∀ x y, ∃ e : H ≃g H, e x = y)
    (hregular : ∀ x, (Finset.univ.filter (H.Adj x)).card = d) : CHSLabels H d := by
  classical
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmean : (d : ℝ) * Fintype.card X ≤ seedMass H Finset.univ Finset.univ := by
    simp only [seedMass,seedDegree_eq_card,hregular,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact le_of_eq (mul_comm _ _)
  obtain ⟨U,hUs,hUavg,hUdegree,hUcut⟩ :=
    exists_induced_expander_seed H (d : ℝ) (1/8) hdR (by norm_num) (by norm_num) hmean
  have hu : (0 : ℝ) < U.card := by linarith
  let base : X := Classical.choice inferInstance
  let K := orbitSeedHull H U
  let q := orbitSeedLabel H U
  let k := orbitHullDegree H U base
  obtain ⟨hsame,hkavg,hkmax⟩ := orbitSeed_regular H U hTrans base
  obtain ⟨hHullSame,hHullAvg⟩ := orbit_hull_degree_retained H U hTrans base
  have h78 : 7*(d : ℝ)/8 ≤ k := retained_mean_bound H U hu hUavg hHullAvg
  have hmin : 3*(d : ℝ)/4 ≤ k := by linarith
  refine ⟨q,orbitSeedDegree H U base,orbitSeedLabel_aut H U,
    retained_mean_bound H U hu hUavg hkavg, hkmax.trans_eq (hregular base), hsame, ?_⟩
  intro x S B T hS
  have hpart : S ∪ T = B := by
    apply Finset.ext
    intro y
    simp only [T, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · exact fun z => z.elim (fun hy => hS hy) And.left
    · intro hy
      by_cases hyS : y ∈ S
      · exact Or.inl hyS
      · exact Or.inr ⟨hy,hyS⟩
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro y hy ht
    have hnot : y ∈ B ∧ y ∉ S := by simpa only [T,Finset.mem_sdiff] using ht
    exact hnot.2 hy
  have hdegree (u : X) (huB : u ∈ B) : (B.filter (K.Adj u)).card = k := by
    have hlabels : q x = q u := (Finset.mem_filter.mp huB).2
    have hset : B.filter (K.Adj u) = Finset.univ.filter (K.Adj u) := by
      apply Finset.ext
      intro y
      change y ∈ B.filter (K.Adj u) ↔ y ∈ Finset.univ.filter (K.Adj u)
      constructor
      · intro hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2⟩
      · intro hy
        have hadj := (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hlabels.trans ((orbitSeedLabel_eq_iff H U u y).mpr hadj.reachable)⟩,hadj⟩
    rw [hset]
    exact hHullSame u
  have hsep : BlockSeparatorBound K.Adj B (k : ℝ) := by
    apply orbit_block_separator_of_component H U x
    intro C instC
    obtain ⟨hcon,htr⟩ := orbit_component_transitive_connected H U hTrans C
    apply transitive_univ_separator_bound _ hcon htr k
    intro u
    rw [orbit_component_degree_eq H U C u,hHullSame u.val]
  have hcut := orbit_cut_profile K.Adj (fun _ _ he => he.symm) B
    hdR hmin (fun u huB => (Nat.cast_le.mpr (hdegree u huB).ge)) hsep
    (fun u huB v _ he => orbit_seed_copy H U B d hdR hUdegree hUcut u v
      (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((Finset.mem_filter.mp huB).2 : q x = q u).trans hz⟩) he) S T hpart hdis
  have hmono : rectangleEdges K.Adj S T ⊆ rectangleEdges H.Adj S T := by
    intro uv huv
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp huv
    exact Finset.mem_filter.mpr ⟨hp, orbitSeedHull_le H U he⟩
  exact hcut.trans (by exact_mod_cast Finset.card_le_card hmono)

/-- Unconditional construction of the frozen physical partition for every
nonempty dense vertex-transitive host at the actual density parameter. -/
theorem host_invariant_partition_and_cuts {n : ℕ} {G : SimpleGraph (V n)} {α : ℝ}
    (hG : Host α G) (ha : 0 < α) (hn : 0 < n) :
    ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α (1/80) G P := by
  letI : Nonempty (V n × Bool) := ⟨(⟨0,hn⟩,false)⟩
  exact host_structure_of_cover_chs hG ha hn
    (fun d hd ht hr => chs_labels_of_transitive_regular _ d hd ht hr)

end
end DenseVTSpanning
