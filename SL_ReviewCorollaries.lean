module

public import SL_ReviewSolutionInterface
public import SL_ManuscriptHamilton
public import SL_AnchorUniform

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section

/-- A partition-free count of failed edges suffices at exactly the same cost. -/
theorem review_global_fault_budget {n extra : ℕ} {ε : ℝ} (P : Partition n)
    {G J : SimpleGraph (V n)} (F : Finset (V n)) (sub : J ≤ G)
    (cost : ((F.card + extra + (EdgePairs J).card : ℕ) : ℝ) ≤ ε*n) :
    Budget ε P G F J extra := by
  classical
  let I := (EdgePairs J).filter (fun e => Internal P e.1 e.2)
  let O := (EdgePairs J).filter (fun e => ¬ Internal P e.1 e.2)
  have union_eq : I ∪ O = EdgePairs J := by
    ext e
    by_cases h : Internal P e.1 e.2 <;> simp [I,O,h]
  have dis : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro e hi ho
    exact (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hi).2
  have total : I.card + O.card = (EdgePairs J).card := by
    rw [← Finset.card_union_of_disjoint dis, union_eq]
  refine ⟨sub,I.card,?_,?_⟩
  · intro x
    let enc (y : V n) : V n × V n := if x < y then (x,y) else (y,x)
    apply Finset.card_le_card_of_injOn enc
    · intro y hy
      change enc y ∈ I
      obtain ⟨adj,core⟩ := (Finset.mem_filter.mp hy).2
      rcases lt_or_gt_of_ne adj.ne with h|h
      · exact (by simpa only [enc,if_pos h] using
          (show (x,y) ∈ I from Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,adj⟩,core⟩))
      · have rev : Internal P y x := ⟨core.1.symm,fun hp => Ne.symm (core.2 hp)⟩
        exact (by simpa only [enc,if_neg (not_lt_of_gt h)] using
          (show (y,x) ∈ I from Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,adj.symm⟩,rev⟩))
    · intro y _ z _ eq
      by_cases hy : x < y <;> by_cases hz : x < z <;>
        simp [enc,hy,hz] at eq <;> grind
  · change ((F.card + extra + I.card + O.card : ℕ) : ℝ) ≤ ε*n
    simpa only [Nat.add_assoc,total] using cost

private theorem review_path_of_routes {n L : ℕ} {ε : ℝ} {G J : SimpleGraph (V n)}
    {F : Finset (V n)} {P : Partition n} (route : RoutesAt ε L G P)
    (budget : Budget ε P G F J 0) : ReviewPaths G J F L := by
  classical
  intro a b distinct safeA safeB room balance
  let R : Request n 1 := ⟨fun _ => n-F.card,fun _ => some (a,b)⟩
  apply route F J budget 1 R
  have hc : F.card ≤ n := by simpa using Finset.card_le_univ F
  refine ⟨by decide,fun _ => room,?_,?_,?_,?_⟩
  · simpa [R] using Nat.sub_add_cancel hc
  · simp [Terminals,R,List.ofFn_succ,distinct]
  · simpa [Terminals,R,List.ofFn_succ] using And.intro safeA safeB
  · intro s hs
    have h := balance s hs
    refine ⟨?_,by simpa [EndpointSign,R] using h⟩
    intro i
    change ((n-F.card)%2=0 ↔ s a ≠ s b)
    have par := surviving_imbalance_parity F s
    cases ha : s a <;> cases hb : s b <;>
      simp [Sign,ha,hb] at h ⊢ <;> omega

private theorem review_factor_of_routes {n L : ℕ} {ε : ℝ} {G J : SimpleGraph (V n)}
    {F : Finset (V n)} {P : Partition n} (route : RoutesAt ε L G P)
    (budget : Budget ε P G F J 0) : ReviewFactors G J F L := by
  classical
  intro k orders hk room total colors
  let R : Request n k := ⟨orders,fun _ => none⟩
  have noTerm (v : V n) : v ∉ Terminals R := by
    intro mem
    rw [← request_lists_flat] at mem
    obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp mem
    simpa [requestEndList,R] using inside
  have terminals : Terminals R = [] := by
    cases eq : Terminals R with
    | nil => rfl
    | cons v vs => exact (noTerm v (by simp [eq])).elim
  apply route F J budget k R
  refine ⟨hk,room,total,?_,?_,?_⟩
  · simp [terminals]
  · simp [terminals]
  · intro s hs
    obtain ⟨zero,even⟩ := colors s hs
    exact ⟨even,by simp [R, EndpointSign, zero]⟩

/-- One partition, fault coefficient, host order and minimum order suffice for
ordinary and marked requests, subdivisions, spanning paths and cycle factors. -/
theorem review_uniform : ReviewUniform := by
  obtain ⟨C,c,hC,hc,hosts⟩ := e18Upper_proof
  let d := min c (1/8:ℝ)
  have hd : 0 < d := lt_min hc (by norm_num)
  have hdc : d ≤ c := min_le_left _ _
  have hd8 : d ≤ 1/8 := min_le_right _ _
  refine ⟨max C 20, d, hC.trans_le (le_max_left _ _), hd, ?_⟩
  intro a ha ha2
  have ha1 : a ≤ 1 := by linarith
  obtain ⟨L,N,h3,hLC,hNC,hs⟩ := hosts a ha ha2
  obtain ⟨M,hLM,scale,hMC⟩ := anchor_order_threshold ha ha1 hLC
  have ha3 : a^3 ≤ a := by
    have h2 : a^2 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le ha1 2
    nlinarith only [mul_le_mul_of_nonneg_right h2 ha.le]
  have density : d*a^3 ≤ a/8 := by
    have hp := mul_le_mul_of_nonneg_right hd8 (pow_nonneg ha.le 3)
    linarith only [hp,ha3]
  refine ⟨M,N,h3.trans hLM,hMC,hNC.trans (le_max_left _ _),?_⟩
  intro n G hn host
  obtain ⟨P,hP,cut,route,sub⟩ := hs n G hn host
  have raiseBudget (F : Finset (V n)) (J : SimpleGraph (V n)) (extra : ℕ)
      (budget : Budget (d*a^3) P G F J extra) : Budget (c*a^3) P G F J extra := by
    obtain ⟨hj,jc,jlocal,jcost⟩ := budget
    exact ⟨hj,jc,jlocal,jcost.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdc
        (pow_nonneg ha.le 3)) (Nat.cast_nonneg n))⟩
  have reduced : RoutesAt (d*a^3) M G P := by
    intro F J budget k R compat
    exact route F J (raiseBudget F J 0 budget) k R (compatible_lower_order hLM compat)
  have subdiv : SubdivisionsAt (d*a^3) M G P := by
    intro F J h H root len budget compatible
    obtain ⟨edges,inj,safe,lengths,total,colors⟩ := compatible
    apply sub F J h H root len (raiseBudget F J h budget)
    exact ⟨edges,inj,safe,fun e he => (Nat.add_le_add_right hLM 1).trans (lengths e he),total,colors⟩
  refine ⟨P,hP,?_,reduced,subdiv,anchor_routes_of_routesAt ha
    (h3.trans hLM) density scale hP reduced,fun _ _ budget =>
      ⟨review_path_of_routes reduced budget,review_factor_of_routes reduced budget⟩⟩
  classical
  intro x S
  dsimp only
  intro hS
  refine le_trans ?_ (cut x S hS)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdc ha.le) (Nat.cast_nonneg n)) (Nat.cast_nonneg _)

/-- The degree hypothesis excludes the finitely many orders below the
asymptotic threshold once its absolute coefficient is enlarged. -/
theorem review_hamiltonian_all_orders :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (G : SimpleGraph (V n)), 0 < n →
      G.Connected → (∀ u v, ∃ e : Equiv.Perm (V n), IsAut G e ∧ e u=v) →
      (∀ u, B*(n : ℝ)^(5/6 : ℝ) ≤ G.degree u) → G.IsHamiltonian := by
  classical
  obtain ⟨A,N,pos,large⟩ := slA13_hamiltonian_five_sixths
  let B := max A ((N:ℝ)+1)
  have aB : A ≤ B := le_max_left _ _
  refine ⟨B,pos.trans_le aB,?_⟩
  intro n G hn conn trans deg
  have n1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have p1 : (1:ℝ) ≤ (n:ℝ)^(5/6:ℝ) := Real.one_le_rpow n1 (by norm_num)
  have bpos : 0 ≤ B := (pos.trans_le aB).le
  have order : N ≤ n := by
    let x : V n := ⟨0,hn⟩
    have dx : G.degree x ≤ n := by
      calc
        G.degree x = (G.neighborFinset x).card := (G.card_neighborFinset_eq_degree x).symm
        _ ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ (G.neighborFinset x)
    have cap : (G.degree x : ℝ) ≤ (n:ℝ) := by exact_mod_cast dx
    have scaled : B ≤ B*(n:ℝ)^(5/6:ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left p1 bpos
    have bdeg := scaled.trans (deg x)
    have lower : (N:ℝ)+1 ≤ B := le_max_right _ _
    exact_mod_cast (show (N:ℝ) ≤ (n:ℝ) by linarith)
  apply large n G order conn trans
  intro u
  exact (mul_le_mul_of_nonneg_right aB (by positivity)).trans (deg u)

end
end DenseVTSpanning
