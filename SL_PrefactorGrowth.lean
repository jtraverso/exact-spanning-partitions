module

public import SL_RectangleRestriction
public import SL_PrefactorSwitch

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The untested origin is removed together with the original successors
of all next-step termini. -/
def prefactorMissedHeads (x : V) (base : Equiv.Perm V) (T : Finset V) : Finset V :=
  Finset.univ \ insert x (T.image base)

/-- The arcs from a reachable terminus to missed heads all charge either
a changed predecessor or the initial successor of a forbidden terminus. -/
theorem prefactor_missed_arcs_le (R : V → V → Prop) [DecidableRel R]
    (x : V) (base : Equiv.Perm V) (S T : Finset V) (d j : ℕ)
    (hwitness : ∀ v ∈ S, ∃ (p : Equiv.Perm V) (F : Finset V),
      (prefactorChanged x base p).card ≤ j ∧ F.card ≤ d ∧
      ∀ w, w ≠ x → R v w → p.symm w ∉ F → p.symm w ∈ T) :
    (rectangleEdges R S (prefactorMissedHeads x base T)).card ≤ S.card * (d+j) := by
  classical
  let Y := prefactorMissedHeads x base T
  have hrow (v : V) (hv : v ∈ S) : (Y.filter (R v)).card ≤ d+j := by
    obtain ⟨p,F,hj,hd,hext⟩ := hwitness v hv
    have hsub : Y.filter (R v) ⊆ F.image base ∪ prefactorChanged x base p := by
      intro w hw
      obtain ⟨hy,harc⟩ := Finset.mem_filter.mp hw
      have hdeny := (Finset.mem_sdiff.mp hy).2
      have hwx : w ≠ x := fun h => hdeny (Finset.mem_insert.mpr (Or.inl h))
      have hwT : w ∉ T.image base := fun h => hdeny (Finset.mem_insert_of_mem h)
      by_cases hdiff : p.symm w ≠ base.symm w
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwx,hdiff⟩)
      have hs : p.symm w = base.symm w := not_ne_iff.mp hdiff
      have hF : p.symm w ∈ F := by
        by_contra hfree
        have hh := hext w hwx harc hfree
        exact hwT (Finset.mem_image.mpr ⟨p.symm w,hh,by rw [hs,base.apply_symm_apply]⟩)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨p.symm w,hF,by rw [hs,base.apply_symm_apply]⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans hd) hj))
  have hcount : (rectangleEdges R S Y).card = ∑ v ∈ S, (Y.filter (R v)).card := by
    simp only [rectangleEdges, Finset.card_filter]
    exact Finset.sum_product S Y (fun z : V × V => if R z.1 z.2 then (1 : ℕ) else 0)
  calc
    _ = ∑ v ∈ S, (Y.filter (R v)).card := hcount
    _ ≤ ∑ _v ∈ S, (d+j) := Finset.sum_le_sum hrow
    _ = _ := by simp [nsmul_eq_mul]

/-- A middle set that has few arcs to the missed heads gains more than
g*m - 1 reachable termini in one extension step. -/
theorem prefactor_rectangle_growth (R : V → V → Prop) [DecidableRel R]
    (x : V) (base : Equiv.Perm V) (S T : Finset V) (c : ℕ)
    (g b τ : ℝ) (hm : 0 < Fintype.card V)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hmid : τ * (Fintype.card V : ℝ) ≤ S.card ∧
      (S.card : ℝ) ≤ (1-τ) * Fintype.card V)
    (hc : (c : ℝ) < b * Fintype.card V)
    (hmiss : (rectangleEdges R S (prefactorMissedHeads x base T)).card ≤ S.card * c) :
    (S.card : ℝ) + g * Fintype.card V - 1 < T.card := by
  classical
  let Y := prefactorMissedHeads x base T
  let M := Fintype.card V
  have htotal : Y.card + (insert x (T.image base)).card = M := by
    simpa only [Y,prefactorMissedHeads,M,Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert x (T.image base)))
  have hden : (insert x (T.image base)).card ≤ T.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hcapacity : M ≤ Y.card + T.card + 1 := by omega
  have hcapR : (M : ℝ) ≤ (Y.card : ℝ) + T.card + 1 := by exact_mod_cast hcapacity
  have hSc : S.card ≤ M := Finset.card_le_univ _
  have hSreal : (S.card : ℝ) ≤ M := by exact_mod_cast hSc
  have hmR : (0:ℝ) < M := by exact_mod_cast hm
  change (S.card : ℝ) + g * M - 1 < T.card
  by_contra! hle
  have hnear : (1-g) * (M : ℝ) ≤ (S.card : ℝ) + Y.card := by linarith
  have hmass := hrect.2 S (Finset.subset_univ _) Y (Finset.subset_univ _) (Or.inl
    (by simpa only [Finset.card_univ] using hmid)) (by simpa only [Finset.card_univ] using hnear)
  simp only [Finset.card_univ] at hmass
  change b * (M : ℝ)^2 ≤ ((rectangleEdges R S Y).card : ℝ) at hmass
  have hbound : ((rectangleEdges R S Y).card : ℝ) ≤ (S.card : ℝ) * c := by exact_mod_cast hmiss
  have htop := hbound.trans (mul_le_mul_of_nonneg_right hSreal (Nat.cast_nonneg c : (0:ℝ)≤c))
  change (c : ℝ) < b * M at hc
  nlinarith only [hmass, htop, mul_lt_mul_of_pos_left hc hmR]

/-- A large set of reachable termini contains a permitted in-neighbour
of the origin whenever the complementary vertices and barred termini do
not exhaust its in-degree. -/
theorem prefactor_closing_arc (R : V → V → Prop) [DecidableRel R]
    (x : V) (S barred : Finset V)
    (h : Fintype.card V + barred.card < S.card + (Finset.univ.filter (fun v => R v x)).card) :
    ∃ v ∈ S, v ∉ barred ∧ R v x := by
  classical
  by_contra! hn
  have hsub : Finset.univ.filter (fun v => R v x) ⊆ (Finset.univ \ S) ∪ barred := by
    intro v hv
    by_cases hs : v ∈ S
    · by_cases hb : v ∈ barred
      · exact Finset.mem_union_right _ hb
      · exact (hn v hs hb (Finset.mem_filter.mp hv).2).elim
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hs⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ] at he
  omega

/-- Termini attained after at most j genuine permitted changes of successor. -/
def prefactorTermini (R : V → V → Prop) (F : Equiv.Perm V → Finset V)
    (x : V) (base : Equiv.Perm V) (j : ℕ) : Finset V :=
  Finset.univ.filter (fun v => ∃ h ≤ j, ∃ p : Equiv.Perm V,
    PrefactorSteps R (fun t w => t.symm w ∉ F t) x base h p ∧ p.symm x = v)

private theorem prefactorTermini_mono (R : V → V → Prop) (F : Equiv.Perm V → Finset V)
    (x : V) (base : Equiv.Perm V) {i j : ℕ} (hij : i ≤ j) :
    prefactorTermini R F x base i ⊆ prefactorTermini R F x base j := by
  intro v hv
  obtain ⟨n,hn,p,hr,he⟩ := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,hn.trans hij,p,hr,he⟩

theorem prefactorTermini_missed_arcs_le (R : V → V → Prop) [DecidableRel R]
    (F : Equiv.Perm V → Finset V) (x : V) (base : Equiv.Perm V) (d j : ℕ)
    (hF : ∀ p, (F p).card ≤ d) :
    (rectangleEdges R (prefactorTermini R F x base j)
      (prefactorMissedHeads x base (prefactorTermini R F x base (j+1)))).card ≤
      (prefactorTermini R F x base j).card * (d+j) := by
  apply prefactor_missed_arcs_le
  intro v hv
  obtain ⟨n,hn,p,hr,he⟩ := (Finset.mem_filter.mp hv).2
  refine ⟨p,F p,(prefactorSteps_changed_le hr).trans hn,hF p,?_⟩
  intro w hw harc hfree
  have hstep := hr.step hw (by simpa only [he] using harc) hfree
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,n+1,Nat.succ_le_succ hn,
    prefactorSwitch x w p,hstep,prefactorSwitch_head x w p⟩

/-- The first layer already contains all but the forbidden and origin
charges from the out-neighbourhood of the initial terminus. -/
theorem prefactorTermini_first_size (R : V → V → Prop) [DecidableRel R]
    (F : Equiv.Perm V → Finset V) (x : V) (base : Equiv.Perm V) :
    (Finset.univ.filter (R (base.symm x))).card ≤
      (prefactorTermini R F x base 1).card + (F base).card + 1 := by
  classical
  let T := prefactorTermini R F x base 1
  have hsub : Finset.univ.filter (R (base.symm x)) ⊆
      insert x ((T.image base) ∪ (F base).image base) := by
    intro w hw
    by_cases hwx : w = x
    · exact Finset.mem_insert.mpr (Or.inl hwx)
    apply Finset.mem_insert_of_mem
    by_cases hf : base.symm w ∈ F base
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hf,base.apply_symm_apply w⟩)
    have hz : PrefactorSteps R (fun t y => t.symm y ∉ F t) x base 0 base := .zero
    have hr := hz.step hwx (Finset.mem_filter.mp hw).2 hf
    have ht : base.symm w ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,1,le_rfl,_,hr,prefactorSwitch_head x w base⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,ht,base.apply_symm_apply w⟩)
  have h₁ := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h₂ := Finset.card_union_le (T.image base) ((F base).image base)
  have h₃ : (T.image base).card ≤ T.card := Finset.card_image_le
  have h₄ : ((F base).image base).card ≤ (F base).card := Finset.card_image_le
  change _ ≤ T.card + _ + 1
  omega

/-- Repeated switches from the initial open factor produce a genuine closed
factor whose final terminus avoids the prescribed barred set. The rectangle
and both degree bounds are on the original arc relation. -/
theorem prefactor_reachable_closure (R : V → V → Prop) [DecidableRel R]
    (F : Equiv.Perm V → Finset V) (x : V) (base : Equiv.Perm V) (barred : Finset V)
    (d K : ℕ) (g b τ : ℝ) (hm : 0 < Fintype.card V)
    (hbase : PrefactorValid R x base) (hF : ∀ p, (F p).card ≤ d)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hbudget : ((d+K : ℕ) : ℝ) < b * Fintype.card V)
    (hout : τ * (Fintype.card V : ℝ) + d + 1 ≤
      ((Finset.univ.filter (R (base.symm x))).card : ℝ))
    (hin : τ * (Fintype.card V : ℝ) + barred.card ≤
      ((Finset.univ.filter (fun v => R v x)).card : ℝ))
    (hsteps : (1-τ) * (Fintype.card V : ℝ) <
      τ * Fintype.card V + K * (g * Fintype.card V - 1)) :
    ∃ j ≤ K+1, ∃ p : Equiv.Perm V,
      PrefactorSteps R (fun t w => t.symm w ∉ F t) x base j p ∧
      p.symm x ∉ barred ∧ ∀ v, R v (p v) := by
  classical
  let S := prefactorTermini R F x base
  let M : ℝ := Fintype.card V
  have hfirst : τ*M ≤ (S 1).card := by
    have hc : ((Finset.univ.filter (R (base.symm x))).card : ℝ) ≤
        ((S 1).card : ℝ) + (F base).card + 1 := by exact_mod_cast prefactorTermini_first_size R F x base
    have hf : ((F base).card : ℝ) ≤ d := Nat.cast_le.mpr (hF base)
    change τ*M + d + 1 ≤ _ at hout
    linarith only [hout,hc,hf]
  have hmono {i j : ℕ} (h : i ≤ j) : ((S i).card : ℝ) ≤ (S j).card :=
    Nat.cast_le.mpr (Finset.card_le_card (prefactorTermini_mono R F x base h))
  have hlarge : (1-τ)*M < ((S (K+1)).card : ℝ) := by
    by_contra! hsmall
    have hgrow (i : ℕ) (hi : i < K) :
        ((S (i+1)).card : ℝ) + g*M - 1 < (S (i+2)).card := by
      have hmj : (d+(i+1) : ℕ) ≤ d+K := Nat.add_le_add_left hi d
      have hj : ((d+(i+1) : ℕ) : ℝ) < b*M := (Nat.cast_le.mpr hmj).trans_lt hbudget
      apply prefactor_rectangle_growth R x base (S (i+1)) (S (i+2)) (d+(i+1)) g b τ hm hrect
      · exact ⟨hfirst.trans (hmono (by omega)), (hmono (show i+1 ≤ K+1 by omega)).trans hsmall⟩
      · exact hj
      · exact prefactorTermini_missed_arcs_le R F x base d (i+1) hF
    have htrace (i : ℕ) (hi : i ≤ K) :
        τ*M + (i : ℝ)*(g*M-1) ≤ ((S (i+1)).card : ℝ) := by
      induction i with
      | zero => simpa using hfirst
      | succ i ih =>
        have hprev := ih (by omega)
        have hstep := hgrow i (by omega)
        rw [Nat.cast_succ]
        linarith only [hprev,hstep]
    change (1-τ)*M < τ*M+(K:ℝ)*(g*M-1) at hsteps
    exact (not_lt_of_ge hsmall) (hsteps.trans_le (htrace K le_rfl))
  have hreach : Fintype.card V + barred.card <
      (S (K+1)).card + (Finset.univ.filter (fun v => R v x)).card := by
    have hR : (Fintype.card V : ℝ) + barred.card <
        ((S (K+1)).card : ℝ) + (Finset.univ.filter (fun v => R v x)).card := by
      change τ*M + _ ≤ _ at hin
      change M + _ < _
      linarith only [hlarge,hin]
    exact_mod_cast hR
  obtain ⟨v,hv,hfree,harc⟩ := prefactor_closing_arc R x (S (K+1)) barred hreach
  obtain ⟨j,hj,p,hp,he⟩ := (Finset.mem_filter.mp hv).2
  exact ⟨j,hj,p,hp,by simpa only [he] using hfree,closePrefactor (prefactorSteps_valid hp hbase) (by simpa only [he] using harc)⟩

/-- The switches close after at most ceil(4/g)+1 moves under an explicit
product-scale size bound and a half-density budget for forbidden termini. -/
theorem prefactor_reachable_closure_at_scale (R : V → V → Prop) [DecidableRel R]
    (F : Equiv.Perm V → Finset V) (x : V) (base : Equiv.Perm V) (barred : Finset V)
    (d : ℕ) (g b τ : ℝ) (hm : 0 < Fintype.card V) (hg : 0 < g) (hg1 : g ≤ 1)
    (ht : 0 ≤ τ) (hgM : 2 ≤ g * Fintype.card V)
    (hbg : 12 ≤ g * (b * Fintype.card V)) (hd : 2*(d : ℝ) ≤ b * Fintype.card V)
    (hbase : PrefactorValid R x base) (hF : ∀ p, (F p).card ≤ d)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g b τ)
    (hout : τ * (Fintype.card V : ℝ) + d + 1 ≤
      ((Finset.univ.filter (R (base.symm x))).card : ℝ))
    (hin : τ * (Fintype.card V : ℝ) + barred.card ≤
      ((Finset.univ.filter (fun v => R v x)).card : ℝ)) :
    ∃ j ≤ ⌈4 / g⌉₊+1, ∃ p : Equiv.Perm V,
      PrefactorSteps R (fun t w => t.symm w ∉ F t) x base j p ∧
      p.symm x ∉ barred ∧ ∀ v, R v (p v) := by
  let M : ℝ := Fintype.card V
  let K := ⌈4 / g⌉₊
  have hmR : 0 < M := Nat.cast_pos.mpr hm
  have hKnon : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hcancel : g*(4/g) = 4 := by field_simp [hg.ne']
  have hKlo : 4 ≤ g*(K:ℝ) := by
    rw [← hcancel]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hg.le
  have hKup : g*(K:ℝ) < 4+g := by
    have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (show 0 ≤ 4 / g by positivity)) hg
    simpa only [mul_add,hcancel,mul_one] using h
  have hbudget : ((d+K : ℕ) : ℝ) < b*M := by
    rw [Nat.cast_add]
    by_contra! h
    change 12 ≤ g*(b*M) at hbg
    change 2*(d:ℝ) ≤ b*M at hd
    nlinarith only [mul_le_mul_of_nonneg_left h hg.le,
      mul_le_mul_of_nonneg_left hd hg.le,hKup,hbg,hg1]
  have hsteps : (1-τ)*M < τ*M+(K:ℝ)*(g*M-1) := by
    change 2 ≤ g*M at hgM
    have hhalf : g*M/2 ≤ g*M-1 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hhalf hKnon,
      mul_le_mul_of_nonneg_right hKlo hmR.le,hmR,mul_nonneg ht hmR.le]
  exact prefactor_reachable_closure R F x base barred d K g b τ hm hbase hF hrect hbudget
    hout hin hsteps

end
end DenseVTSpanning
