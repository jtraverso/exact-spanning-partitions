module

public import SL_FreePoolDegrees
public import SL_FreePoolRectangles
public import SL_JointLayerGood

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section
variable {n : ℕ} {I Z : Type*} [Fintype I] [LinearOrder I] [Nonempty I]

/-- The surviving physical adjacency after omitting a prescribed mate. -/
def poolArcWeight (G J : SimpleGraph (V n)) (diagonal : V n → Option (V n))
    (u v : V n) : ℝ :=
  if survivingRectangleRelation G.Adj J.Adj diagonal u v then 1 else 0

/-- For b=false, tests the row of x; for b=true, tests the column of x.
The two sources may be sampled positions or fixed external anchors. -/
def poolOrientedWeight (G J : SimpleGraph (V n)) (diagonal : V n → Option (V n))
    (e f : I ↪ V n) (left right : Z → V n) (b : Bool) (x : Z) (y : I) : ℝ :=
  if b then poolArcWeight G J diagonal (e y) (right x) else poolArcWeight G J diagonal (left x) (f y)

private theorem indicator_eq_pool_arc (G J : SimpleGraph (V n))
    (diagonal : V n → Option (V n)) (u v : V n) (p : Prop) (d : Decidable p)
    (h : p ↔ survivingRectangleRelation G.Adj J.Adj diagonal u v) :
    @ite ℝ p d 1 0 = poolArcWeight G J diagonal u v := by
  by_cases hp : p
  · simp only [poolArcWeight,if_pos hp,if_pos (h.mp hp)]
  · simp only [poolArcWeight,if_neg hp,if_neg (fun q => hp (h.mpr q))]

private theorem pool_oriented_unit {Q : Type*} (G J : SimpleGraph (V n))
    (diagonal : V n → Option (V n)) (e f : I ↪ V n) (l r : Q → V n) (b : Bool) (x : Q) (i : I) :
    0 ≤ poolOrientedWeight G J diagonal e f l r b x i ∧
      poolOrientedWeight G J diagonal e f l r b x i ≤ 1 := by
  cases b <;> simp only [poolOrientedWeight,poolArcWeight,Bool.false_eq_true,ite_false,ite_true]
    <;> split <;> norm_num

private theorem pool_oriented_means {Q : Type*} (G J : SimpleGraph (V n))
    (diagonal : V n → Option (V n)) (e f : I ↪ V n) (l r : Q → V n) (a : ℝ)
    (hl : ∀ x, a ≤ populationMean (fun i => poolArcWeight G J diagonal (l x) (f i)) ∧
      populationMean (fun i => poolArcWeight G J diagonal (l x) (f i)) ≤ 2*a)
    (hr : ∀ x, a ≤ populationMean (fun i => poolArcWeight G J diagonal (e i) (r x)) ∧
      populationMean (fun i => poolArcWeight G J diagonal (e i) (r x)) ≤ 2*a)
    (b : Bool) (x : Q) : a ≤ populationMean (poolOrientedWeight G J diagonal e f l r b x) ∧
      populationMean (poolOrientedWeight G J diagonal e f l r b x) ≤ 2*a := by
  cases b
  · exact hl x
  · exact hr x

private theorem room_cost {P : Partition n} {u : V n} {e : I ↪ V n} {c : ℝ} {j k : ℕ}
    (h : physicalPoolRoom P u e c k) (hj : (j : ℝ) ≤ c) :
    2*((coreTargets P u \ Finset.univ.map e).card+j+1) ≤ k := by
  have hroom := h.2
  exact_mod_cast (show (2:ℝ)*(((coreTargets P u \ Finset.univ.map e).card : ℝ)+j+1) ≤ k by linarith)

set_option maxHeartbeats 900000 in
/-- The actual physical incidence matrices and external anchors satisfy the
joint sampling hypotheses in both orientations. The incident fault cap is
obtained from the frozen fault budget. The two opposite pools can be indexed
by distinct embeddings, with an injective partial diagonal for omitted mates. -/
theorem physical_layer_source_of_core (G J : SimpleGraph (V n)) (P : Partition n)
    (F : Finset (V n)) (extra k : ℕ) (ε : ℝ) (hbudget : Budget ε P G F J extra)
    (hdegree : ∀ u, CoreDegree G P u = k)
    (diagonal : V n → Option (V n))
    (hinj : ∀ x y z, z ∈ (diagonal x).toFinset → z ∈ (diagonal y).toFinset → x=y)
    (A B : Finset (V n)) (e f : I ↪ V n) (left right : Z → V n)
    (he : Finset.univ.map e ⊆ A) (hf : Finset.univ.map f ⊆ B)
    (hleft : ∀ z, left z ∈ A) (hright : ∀ z, right z ∈ B)
    (hA : ∀ u ∈ A, physicalPoolRoom P u f (ε*n-(F.card+extra : ℕ)) k)
    (hB : ∀ v ∈ B, physicalPoolRoom P v e (ε*n-(F.card+extra : ℕ)) k)
    (g β τ : ℝ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : 0 ≤ β)
    (ht : 0 ≤ τ) (ht1 : τ ≤ 1/4)
    (hrect : TwoSidedRectangle G.Adj A B g β τ)
    (hkeep : (1-g/4)*(A.card : ℝ) ≤ Fintype.card I)
    (hfaultloss : (ε*n-(F.card+extra : ℕ)+1)*(A.card : ℝ) ≤ β*(A.card : ℝ)^2/2) :
    PermutationSampling.JointLayerSource (poolOrientedWeight G J diagonal e f e f)
      (poolOrientedWeight G J diagonal e f left right)
      (g/2) (β/2) (2*τ) ((k : ℝ)/(2*(Fintype.card I : ℝ))) 2 := by
  classical
  obtain ⟨j,hj,hbudget'⟩ := budget_internal_degree_witness hbudget
  have hj' : (j : ℝ) ≤ ε*n - (F.card+extra : ℕ) := by
    push_cast at hbudget' ⊢
    linarith
  have heA (i : I) : e i ∈ A := he (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hfB (i : I) : f i ∈ B := hf (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hcost := (mul_le_mul_of_nonneg_right (add_le_add hj' (le_refl (1:ℝ)))
    (Nat.cast_nonneg A.card : (0:ℝ) ≤ _)).trans hfaultloss
  have hfail (u : V n) (hu : u ∈ Finset.univ.map e) :
      ((Finset.univ.map f).filter (fun v => G.Adj u v ∧ J.Adj u v)).card ≤ j := by
    refine (Finset.card_le_card ?_).trans (hj u)
    intro v hv
    obtain ⟨hp,_,hJ⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ,(Finset.mem_filter.mp ((hA u (he hu)).1 hp)).2⟩
  have hr := faulted_pool_weighted_tests G.Adj J.Adj diagonal A B e f he hf g β τ
    hg hg1 hb ht ht1 hkeep j hfail hcost hrect
  let a := (k : ℝ)/(2*(Fintype.card I : ℝ))
  have lmean (u : V n) (hu : u ∈ A) :
      a ≤ populationMean (fun i => poolArcWeight G J diagonal u (f i)) ∧
      populationMean (fun i => poolArcWeight G J diagonal u (f i)) ≤ 2*a := by
    have ho : ((Finset.univ.map f).filter (fun v => v ∈ (diagonal u).toFinset)).card ≤ 1 := by
      refine (Finset.card_le_card (show (Finset.univ.map f).filter (fun v => v ∈ (diagonal u).toFinset)
        ⊆ (diagonal u).toFinset from fun _ hv => (Finset.mem_filter.mp hv).2)).trans ?_
      cases diagonal u <;> simp
    have eq (i : I) (d : Decidable (G.Adj u (f i) ∧ ¬ J.Adj u (f i) ∧ f i ∉ (diagonal u).toFinset)) :
        @ite ℝ _ d 1 0 = poolArcWeight G J diagonal u (f i) :=
      indicator_eq_pool_arc G J diagonal u (f i) _ d Iff.rfl
    have h := physical_pool_degree_mean G J P u f (fun v => v ∈ (diagonal u).toFinset) j k
      (hdegree u) (hA u hu).1 (hj u) ho (room_cost (hA u hu) hj')
    dsimp only at h
    simpa only [eq] using h
  have rmean (v : V n) (hv : v ∈ B) :
      a ≤ populationMean (fun i => poolArcWeight G J diagonal (e i) v) ∧
      populationMean (fun i => poolArcWeight G J diagonal (e i) v) ≤ 2*a := by
    let excluded (x : V n) := v ∈ (diagonal x).toFinset
    have ho : ((Finset.univ.map e).filter excluded).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      exact hinj x y v (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have h := physical_pool_degree_mean G J P v e excluded j k
      (hdegree v) (hB v hv).1 (hj v) ho (room_cost (hB v hv) hj')
    have eq (i : I) (d : Decidable (G.Adj v (e i) ∧ ¬ J.Adj v (e i) ∧ ¬ excluded (e i))) :
        @ite ℝ _ d 1 0 = poolArcWeight G J diagonal (e i) v := by
      apply indicator_eq_pool_arc
      exact ⟨fun z => ⟨z.1.symm,fun hJ => z.2.1 hJ.symm,z.2.2⟩,
        fun z => ⟨z.1.symm,fun hJ => z.2.1 hJ.symm,z.2.2⟩⟩
    dsimp only at h
    simpa only [eq] using h
  have matrixMean := pool_oriented_means G J diagonal e f e f a
    (fun i => lmean _ (heA i)) (fun i => rmean _ (hfB i))
  have anchorMean := pool_oriented_means G J diagonal e f left right a
    (fun z => lmean _ (hleft z)) (fun z => rmean _ (hright z))
  refine ⟨fun b x y => (pool_oriented_unit G J diagonal e f e f b x y).1,
    fun b x y => (pool_oriented_unit G J diagonal e f e f b x y).2,
    fun b x y => (pool_oriented_unit G J diagonal e f left right b x y).1,
    fun b x y => (pool_oriented_unit G J diagonal e f left right b x y).2,?_,
    fun b x => (matrixMean b x).1,fun b x => (matrixMean b x).2,
    fun b x => (anchorMean b x).1,fun b x => (anchorMean b x).2⟩
  intro b
  cases b
  · exact hr.1
  · exact hr.2

end
end DenseVTSpanning
