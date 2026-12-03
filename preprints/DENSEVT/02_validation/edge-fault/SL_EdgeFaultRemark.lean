module

public import SL_ReviewFaultObstruction

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section

/-- The precisely specified edge fault set at a vertex. -/
def failedStar {n : ℕ} (G : SimpleGraph (V n)) (x : V n) : SimpleGraph (V n) where
  Adj u v := G.Adj u v ∧ (u = x ∨ v = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Count the failed edges using the manuscript's increasing edge representatives. -/
theorem failedStar_card {n : ℕ} (G : SimpleGraph (V n)) (x : V n) :
    (EdgePairs (failedStar G x)).card = G.degree x := by
  classical
  let rep (y : V n) : V n × V n := if x < y then (x,y) else (y,x)
  have inj : Function.Injective rep := by
    intro v w heq
    by_cases hv : x < v <;> by_cases hw : x < w <;>
      simp [rep,hv,hw] at heq <;> aesop
  calc
    (EdgePairs (failedStar G x)).card = (G.neighborFinset x).card := by
      symm
      refine Finset.card_bij (fun y _ => rep y) ?_ ?_ ?_
      · intro y hy
        have ha : G.Adj x y := by simpa using hy
        by_cases h : x < y
        · exact (by simpa only [rep,if_pos h] using
            (show (x,y) ∈ EdgePairs (failedStar G x) from
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ha, Or.inl rfl⟩))
        · have h' : y < x := lt_of_le_of_ne (le_of_not_gt h) ha.ne.symm
          exact (by simpa only [rep,if_neg h] using
            (show (y,x) ∈ EdgePairs (failedStar G x) from
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h', ha.symm, Or.inr rfl⟩))
      · intro a _ b _ hab
        exact inj hab
      · rintro ⟨a,b⟩ hab
        have info : a < b ∧ G.Adj a b ∧ (a = x ∨ b = x) := (Finset.mem_filter.mp hab).2
        rcases info.2.2 with ha|hb
        · subst a
          exact ⟨b, by simpa using info.2.1, by simp [rep,info.1]⟩
        · subst b
          exact ⟨a, by simpa using info.2.1.symm, by simp [rep,not_lt_of_gt info.1]⟩
    _ = G.degree x := G.card_neighborFinset_eq_degree x

/-- A surviving vertex with all incident edges failed precludes a spanning
partition if each component has at least two vertices. -/
theorem failedStar_blocks_routes {n k : ℕ} (G : SimpleGraph (V n)) (x : V n)
    {F : Finset (V n)} {R : Request n k} (safe : x ∉ F)
    (orders : ∀ i, 2 ≤ R.order i) : ¬ PhysicalPartition G (failedStar G x) F R := by
  rintro ⟨W, _, cover, steps, _⟩
  obtain ⟨i,j,hx⟩ := (cover x).mp safe
  by_cases next : j.val + 1 < R.order i
  · let l : Fin (R.order i) := ⟨j.val+1,next⟩
    have edge := steps i j l rfl
    exact edge.2.2.2 ⟨edge.2.2.1, Or.inl hx⟩
  · have lower := orders i
    have bound := j.isLt
    let l : Fin (R.order i) := ⟨j.val-1,by omega⟩
    have index : l.val + 1 = j.val := by dsimp [l]; omega
    have edge := steps i l j index
    exact edge.2.2.2 ⟨edge.2.2.1, Or.inr hx⟩

/-- On arbitrarily large odd-cycle blowups the edge faults alone have charge
2s, fraction 2/q, and destroy a compatible spanning-cycle request. -/
theorem review_linear_edge_fault_obstruction (α : ℝ) (ha : 0 < α) (small : α ≤ 2/5)
    (L N : ℕ) :
    ∃ (q s : ℕ) (G : SimpleGraph (V (q*s))) (x : V (q*s))
      (J : SimpleGraph (V (q*s))) (R : Request (q*s) 1),
      5 ≤ q ∧ q % 2 = 1 ∧ 2 ≤ s ∧ N ≤ q*s ∧
      Host α G ∧ (¬ ∃ c, Colouring G c) ∧ (∀ y, G.degree y = 2*s) ∧
      J = failedStar G x ∧ J ≤ G ∧ (EdgePairs J).card = 2*s ∧
      α ≤ 2/(q:ℝ) ∧ 2/(q:ℝ) < α/(1-α) ∧
      R.ends 0 = none ∧ R.order 0 = q*s ∧ Compatible G ∅ L R ∧
      ¬ PhysicalPartition G J ∅ R := by
  classical
  obtain ⟨q,s,G,x,F,R₀,hq,odd,hs,hN,host,nonbip,degree,_,_,_,density,upper,_⟩ :=
    review_linear_fault_obstruction α ha small L (max (max L 3) N)
  have room : max (max L 3) N ≤ q*s := hN
  have hL : L ≤ q*s := by omega
  have h3 : 3 ≤ q*s := by omega
  let R : Request (q*s) 1 := ⟨fun _ => q*s, fun _ => none⟩
  have compatible : Compatible G ∅ L R := by
    refine ⟨by decide,fun _ => hL,?_,?_,?_,?_⟩
    · simp [R]
    · simp [Terminals,R,List.ofFn_succ]
    · simp [Terminals,R,List.ofFn_succ]
    · intro c hc
      exact (nonbip ⟨c,hc⟩).elim
  exact ⟨q,s,G,x,failedStar G x,R,hq,odd,hs,by omega,host,nonbip,degree,
    rfl,fun _ _ h => h.1,(failedStar_card G x).trans (degree x),
    density,upper,rfl,rfl,compatible,failedStar_blocks_routes G x (by simp) (fun _ => by
      change 2 ≤ q*s
      omega)⟩

end
end DenseVTSpanning

#print axioms DenseVTSpanning.failedStar_card
#print axioms DenseVTSpanning.failedStar_blocks_routes
#print axioms DenseVTSpanning.review_linear_edge_fault_obstruction
