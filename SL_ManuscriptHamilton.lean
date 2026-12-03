module

public import SL_PairedHostRouting
public import SL_Incidence
public import SL_GaugedRequest

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {G : SimpleGraph (V n)}

/-- The signed degree sum vanishes for every bipartition of a positive
regular graph, so its two classes have equal cardinalities. -/
private theorem regular_imbalance_zero {d : ℕ} (hd : 0 < d) (regular : ∀ x, G.degree x = d)
    (s : V n → Bool) (hs : Colouring G s) : Imbalance ∅ s = 0 := by
  classical
  have h := edgePairs_sum_end_weights G (fun x => Sign (s x))
  have hz : (∑ e ∈ EdgePairs G, (Sign (s e.1) + Sign (s e.2))) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have diff := hs _ _ (Finset.mem_filter.mp he).2.2
    exact (show ∀ a b : Bool, a ≠ b → Sign a + Sign b = 0 by decide) _ _ diff
  rw [hz] at h
  simp only [regular, ← Finset.mul_sum] at h
  have hz' : (∑ x : V n, Sign (s x)) = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast (Nat.ne_of_gt hd))
  simpa [Imbalance] using hz'

private theorem regular_bipartite_order_even {d : ℕ} (hd : 0 < d) (regular : ∀ x, G.degree x = d)
    (s : V n → Bool) (hs : Colouring G s) : n % 2 = 0 := by
  have hh := surviving_imbalance_parity (∅ : Finset (V n)) s
  rw [regular_imbalance_zero hd regular s hs] at hh
  simp at hh
  omega

/-- Requesting a single spanning cycle gives the standard Mathlib predicate,
including for nonbipartite hosts. The only parity hypothesis in the routing
interface is checked from regularity whenever the host has a two-colouring. -/
theorem one_spanning_cycle_of_routes {n L d : ℕ} {ε : ℝ} {G : SimpleGraph (V n)}
    {P : Partition n} (route : RoutesAt ε L G P) (hε : 0 ≤ ε) (hn : 3 ≤ n)
    (room : L ≤ n) (hd : 0 < d) (reg : ∀ v, G.degree v = d) : G.IsHamiltonian := by
  classical
  let R : Request n 1 := ⟨fun _ => n, fun _ => none⟩
  have request : Compatible G ∅ L R := by
    refine ⟨by decide,fun _ => room,?_,?_,?_,?_⟩
    · simp [R]
    · simp [Terminals,R,List.ofFn_succ]
    · simp
    · intro s hs
      refine ⟨fun _ => regular_bipartite_order_even hd reg s hs,?_⟩
      simp [EndpointSign,R,regular_imbalance_zero hd reg s hs]
  have budget : Budget ε P G ∅ ⊥ 0 := by
    refine ⟨bot_le,0,?_,?_⟩
    · intro u
      simp
    · simpa [EdgePairs] using mul_nonneg hε (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  obtain ⟨W,inj,surj,steps,closed⟩ := route ∅ ⊥ budget 1 R request
  let w : Fin n → V n := W 0
  let l := List.ofFn w
  have nonempty : l ≠ [] := by
    intro h
    have eq := List.ofFn_eq_nil_iff.mp h
    omega
  have distinct : Function.Injective w := by
    intro i j e
    have he : (⟨0,i⟩ : (j : Fin 1) × Fin (R.order j)) = ⟨0,j⟩ := inj e
    apply Fin.ext
    exact congrArg (fun z : (j : Fin 1) × Fin (R.order j) => z.2.val) he
  have all (v : V n) : v ∈ l := by
    obtain ⟨i,j,hj⟩ := (surj v).mp (by simp)
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact List.mem_ofFn.mpr ⟨j,hj⟩
  have nodup : l.Nodup := by
    apply List.pairwise_ofFn.mpr
    intro i j hij eq
    exact hij.ne (distinct eq)
  have chain : l.IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro i hi
    exact (steps 0 ⟨i,by change i < n; omega⟩ ⟨i+1,hi⟩ rfl).2.2.1
  let p := SimpleGraph.Walk.ofSupport l nonempty chain
  have support : p.support = l := SimpleGraph.Walk.support_ofSupport _ _
  have path : p.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simpa only [support] using nodup
  have endEdge : G.Adj (l.getLast nonempty) (l.head nonempty) := by
    change G.Adj ((List.ofFn w).getLast _) ((List.ofFn w).head _)
    rw [List.getLast_ofFn,List.head_ofFn]
    have last := (show 3 ≤ n ∧ ∀ u v : Fin n, u.val+1=n → v.val=0 →
        GoodEdge G ⊥ ∅ (w u) (w v) from closed 0).2
    exact (last _ _ (by dsimp; omega) rfl).2.2.1
  let cycle := SimpleGraph.Walk.cons endEdge p
  have plen : p.length = n-1 := by simp [p,l]
  have clen : 3 ≤ cycle.length := by change 3 ≤ p.length+1; omega
  have tailEq : cycle.tail = p.copy (by simp [cycle]) rfl := by simp [cycle]
  have tailPath : cycle.tail.IsPath := by rw [tailEq]; simpa using path
  have cyc := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨tailPath,clen⟩
  have tc : cycle.tail.IsHamiltonian := by
    apply tailPath.isHamiltonian_of_mem
    intro v
    rw [tailEq]
    simpa [support] using all v
  exact fun _ => ⟨_,cycle,⟨cyc,tc⟩⟩

/-- The degree exponent is uniform over all sufficiently large connected
vertex-transitive finite simple graphs, including bipartite graphs. -/
theorem slA13_hamiltonian_five_sixths :
    ∃ (A : ℝ) (N : ℕ), 0 < A ∧ ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n →
      G.Connected → (∀ u v, ∃ e : Equiv.Perm (V n), IsAut G e ∧ e u=v) →
      (∀ u, A*(n : ℝ)^(5/6 : ℝ) ≤ G.degree u) → G.IsHamiltonian := by
  classical
  obtain ⟨C,c,hC,hc,upper⟩ := e18Upper_proof
  let A := max 1 C
  have h1 : (1:ℝ) ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le h1
  refine ⟨A,max 3 ⌈64*C⌉₊,hA,?_⟩
  intro n G hN conn trans lower
  have n3 := (le_max_left 3 ⌈64*C⌉₊).trans hN
  have hn : 0 < n := by omega
  have nr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let u₀ : V n := ⟨0,hn⟩
  let d := G.degree u₀
  have reg (v : V n) : G.degree v=d := by
    obtain ⟨e,he,eq⟩ := trans u₀ v
    let f : G ≃g G := { toEquiv := e, map_rel_iff' := by intro x y; exact he x y }
    exact (congrArg (fun z => G.degree z) eq.symm).trans (f.degree_eq u₀)
  have bound : A*(n:ℝ)^(5/6:ℝ) ≤ (d:ℝ) := lower u₀
  have dp : 0 < (d:ℝ) := (mul_pos hA (Real.rpow_pos_of_pos nr _)).trans_le bound
  have p5 : ((n:ℝ)^(5/6:ℝ))^6 = (n:ℝ)^5 := by
    calc
      _ = ((n:ℝ)^(5/6:ℝ))^((6:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ = (n:ℝ)^((5/6:ℝ)*(6:ℕ)) := (Real.rpow_mul nr.le _ _).symm
      _ = _ := by norm_num
  have ca : C ≤ A^6 := calc
    C ≤ A := le_max_right _ _
    _ ≤ A * A^5 := by
      have b : (1:ℝ) ≤ A^5 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h1 5
      simpa using mul_le_mul_of_nonneg_left b hA.le
    _ = _ := by ring
  have raw := pow_le_pow_left₀ (mul_nonneg hA.le (Real.rpow_nonneg nr.le _)) bound 6
  rw [mul_pow,p5] at raw
  have sixth : C*(n:ℝ)^5 ≤ (d:ℝ)^6 :=
    (mul_le_mul_of_nonneg_right ca (by positivity)).trans raw
  let α := min ((d:ℝ)/n) (1/2)
  have ha : 0 < α := lt_min (div_pos dp nr) (by norm_num)
  have half : α ≤ 1/2 := min_le_right _ _
  have cap : C ≤ (n:ℝ)*α^6 := by
    by_cases h : (d:ℝ)/n ≤ 1/2
    · dsimp only [α]
      rw [min_eq_left h, show (n:ℝ)*((d:ℝ)/n)^6 = (d:ℝ)^6/(n:ℝ)^5 by
        field_simp [nr.ne'] <;> ring]
      exact (le_div_iff₀ (pow_pos nr 5)).mpr sixth
    · have big : 64*C ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_right _ _).trans hN))
      dsimp only [α]
      rw [min_eq_right (le_of_not_ge h)]
      nlinarith only [big]
  have host : Host α G := ⟨conn,trans,fun v => by
    rw [reg v]
    exact (le_div_iff₀ nr).mp (min_le_left _ _)⟩
  obtain ⟨L,N',L3,lcap,ncap,router⟩ := upper α ha half
  have threshold (k : ℕ) (hk : (k:ℝ)*α^6 ≤ C) : k ≤ n := Nat.cast_le.mp
    (le_of_mul_le_mul_right (hk.trans cap) (pow_pos ha 6))
  obtain ⟨P,_,_,routes,_⟩ := router n G (threshold N' ncap) host
  exact one_spanning_cycle_of_routes routes (by positivity) n3 (threshold L lcap)
    (Nat.cast_pos.mp dp) reg

end
end DenseVTSpanning
