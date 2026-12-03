module

public import SL_Lower

@[expose] public section
namespace DenseVTSpanning
open scoped Classical
noncomputable section

/-- Every requested component of order at least two needs a surviving edge
at each of its vertices. An isolated survivor rules out the whole partition. -/
theorem review_isolated_survivor_obstruction {n k : ℕ}
    {G J : SimpleGraph (V n)} {F : Finset (V n)} {R : Request n k} {x : V n}
    (safe : x ∉ F) (isolated : ∀ y, G.Adj x y → y ∈ F)
    (orders : ∀ i, 2 ≤ R.order i) : ¬ PhysicalPartition G J F R := by
  rintro ⟨W, _, cover, steps, _⟩
  obtain ⟨i,j,hx⟩ := (cover x).mp safe
  by_cases next : j.val + 1 < R.order i
  · let l : Fin (R.order i) := ⟨j.val+1,next⟩
    have edge := steps i j l rfl
    exact edge.2.1 (isolated _ (hx ▸ edge.2.2.1))
  · have lower := orders i
    have bound := j.isLt
    let l : Fin (R.order i) := ⟨j.val-1,by omega⟩
    have index : l.val + 1 = j.val := by dsimp [l]; omega
    have edge := steps i l j index
    exact edge.1 (isolated _ (hx ▸ edge.2.2.1.symm))

/-- In a nonbipartite graph, deleting precisely the neighbors of x gives a
compatible single-cycle request at every threshold below the surviving order.
The loss count equals the degree of x, for every edge-fault graph J. -/
theorem review_neighborhood_cycle_obstruction {n L : ℕ}
    (G J : SimpleGraph (V n)) (x : V n)
    (nonbip : ¬ ∃ s, Colouring G s) (long : L ≤ n - G.degree x)
    (enough : 3 ≤ n - G.degree x) :
    ∃ (F : Finset (V n)) (R : Request n 1), F = G.neighborFinset x ∧ F.card = G.degree x ∧ x ∉ F ∧
      R.ends 0 = none ∧ R.order 0 = n - G.degree x ∧ Compatible G F L R ∧
      ¬ PhysicalPartition G J F R := by
  classical
  let F := G.neighborFinset x
  let R : Request n 1 := ⟨fun _ => n - G.degree x, fun _ => none⟩
  have size : F.card = G.degree x := by
    exact G.card_neighborFinset_eq_degree x
  have fits : F.card ≤ n := by
    simpa [V] using (Finset.card_le_univ F)
  have safe : x ∉ F := by simp [F]
  have compatible : Compatible G F L R := by
    refine ⟨by decide,fun _ => long,?_,?_,?_,?_⟩
    · simp [R,← size,Nat.sub_add_cancel fits]
    · simp [Terminals,R,List.ofFn_succ]
    · simp [Terminals,R,List.ofFn_succ]
    · intro s hs
      exact (nonbip ⟨s,hs⟩).elim
  refine ⟨F,R,rfl,size,safe,rfl,rfl,compatible,?_⟩
  exact review_isolated_survivor_obstruction safe
    (fun y hy => (SimpleGraph.mem_neighborFinset _ _ _).mpr hy)
    (fun _ => (by omega : 2 ≤ n - G.degree x))

/-- For each density up to two fifths and every proposed pair of thresholds
there is an arbitrarily large nonbipartite transitive host and a compatible
single-cycle request obstructed by exactly one vertex neighborhood. Its fault
fraction is 2/q, with alpha <= 2/q < alpha/(1-alpha). -/
theorem review_linear_fault_obstruction (α : ℝ) (ha : 0 < α) (small : α ≤ 2/5)
    (L N : ℕ) :
    ∃ (q s : ℕ) (G : SimpleGraph (V (q*s))) (x : V (q*s))
      (F : Finset (V (q*s))) (R : Request (q*s) 1),
      5 ≤ q ∧ q % 2 = 1 ∧ 2 ≤ s ∧ N ≤ q*s ∧
      Host α G ∧ (¬ ∃ c, Colouring G c) ∧ (∀ y, G.degree y = 2*s) ∧
      F = G.neighborFinset x ∧ F.card = 2*s ∧ x ∉ F ∧ α ≤ 2/(q:ℝ) ∧ 2/(q:ℝ) < α/(1-α) ∧
      R.ends 0 = none ∧ R.order 0 = q*s - 2*s ∧ Compatible G F L R ∧
      ¬ PhysicalPartition G ⊥ F R := by
  classical
  have scale : (0:ℝ) ≤ 2/α - 2 := by
    have h : 2 ≤ 2/α := (le_div_iff₀ ha).mpr (by linarith)
    linarith
  obtain ⟨q,hq,odd,density,_,_,near⟩ := oddPeriodAtDensity ha small 0 (by simpa using scale)
  have qr : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have denom : 0 < 1-α := by linarith
  have sharper : 2/(q:ℝ) < α/(1-α) := by
    have h := (div_lt_iff₀ ha).mp near
    apply (div_lt_div_iff₀ qr denom).mpr
    nlinarith
  let s := max L N + 3
  have hs : 2 ≤ s := by dsimp [s]; omega
  have Ls : L ≤ s := by dsimp [s]; omega
  have Ns : N ≤ s := by dsimp [s]; omega
  have large : 5*s ≤ q*s := Nat.mul_le_mul_right s hq
  have room : 3 ≤ q*s - 2*s := by omega
  have length : L ≤ q*s-2*s := by omega
  obtain ⟨G,_,x,_,host,nc,degree,_,_,_⟩ := existsCycleBlowupWithDegree q s hq odd hs
  have weak : Host α G := by
    refine ⟨host.1,host.2.1,?_⟩
    intro y
    exact (mul_le_mul_of_nonneg_right density (Nat.cast_nonneg (q*s) : (0:ℝ) ≤ (q*s:ℕ))).trans (host.2.2 y)
  obtain ⟨F,R,neighborhood,count,safe,ends,order,compat,bad⟩ :=
    review_neighborhood_cycle_obstruction G ⊥ x nc
      (by simpa only [degree x] using length) (by simpa only [degree x] using room)
  exact ⟨q,s,G,x,F,R,hq,odd,hs,by omega,weak,nc,degree,neighborhood,count.trans (degree x),safe,
    density,sharper,ends,by simpa only [degree x] using order,compat,bad⟩

end
end DenseVTSpanning

