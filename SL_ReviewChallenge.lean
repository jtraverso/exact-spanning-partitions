module

public import Mathlib

@[expose] public section

/-! Statement-only challenge for the dense vertex-transitive spanning-linkage project.
The host and target vertex sets are finite ordinals. All witnesses are physical
vertices and actual edges of the given host. The fifteen statements below use these definitions. -/

namespace DenseVTSpanning

open scoped BigOperators
noncomputable section

abbrev V (n : ℕ) := Fin n

def IsAut {n : ℕ} (G : SimpleGraph (V n)) (e : Equiv.Perm (V n)) : Prop :=
  ∀ x y, G.Adj (e x) (e y) ↔ G.Adj x y

def Host {n : ℕ} (α : ℝ) (G : SimpleGraph (V n)) : Prop := by
  classical
  exact G.Connected ∧
    (∀ x y, ∃ e : Equiv.Perm (V n), IsAut G e ∧ e x = y) ∧
    (∀ x, α * (n : ℝ) ≤ (G.degree x : ℝ))

structure Partition (n : ℕ) where
  r : ℕ
  block : V n → Fin r
  paired : Bool
  side : V n → Bool

def SameLift {n : ℕ} (P : Partition n) (x y : V n × Bool) : Prop :=
  P.block x.1 = P.block y.1 ∧
    (P.paired = true → (x.2 = P.side x.1 ↔ y.2 = P.side y.1))

def LiftAdj {n : ℕ} (G : SimpleGraph (V n)) (x y : V n × Bool) : Prop :=
  x.2 ≠ y.2 ∧ G.Adj x.1 y.1

def Internal {n : ℕ} (P : Partition n) (u v : V n) : Prop :=
  P.block u = P.block v ∧ (P.paired = true → P.side u ≠ P.side v)

def CoreDegree {n : ℕ} (G : SimpleGraph (V n)) (P : Partition n) (u : V n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => G.Adj u v ∧ Internal P u v)).card

/-- Uniform degree, coarse invariance and coherent half-swaps, followed by
connectivity on each fixed or exchanged block of the actual bipartite double cover. -/
def Admissible {n : ℕ} (α : ℝ) (G : SimpleGraph (V n)) (P : Partition n) : Prop := by
  classical
  exact 0 < P.r ∧ (P.r : ℝ) * α ≤ 2 ∧ Function.Surjective P.block ∧
    (∀ e : Equiv.Perm (V n), IsAut G e → ∀ u v,
      (P.block (e u) = P.block (e v) ↔ P.block u = P.block v) ∧
      (P.paired = true → P.block u = P.block v →
        (P.side (e u) = P.side (e v) ↔ P.side u = P.side v))) ∧
    (P.paired = true → ∀ i : Fin P.r,
      (Finset.univ.filter (fun u => P.block u = i ∧ P.side u = true)).card =
      (Finset.univ.filter (fun u => P.block u = i ∧ P.side u = false)).card) ∧
    (∃ d : ℕ, 0 < d ∧ α * (n : ℝ) / 2 ≤ (d : ℝ) ∧ ∀ u, CoreDegree G P u = d) ∧
    (∀ x y : V n × Bool, SameLift P x y →
      Relation.ReflTransGen (fun a b => SameLift P a b ∧ LiftAdj G a b) x y)

def TruncatedCuts {n : ℕ} (α c : ℝ) (G : SimpleGraph (V n)) (P : Partition n) : Prop := by
  classical
  exact ∀ x : V n × Bool, ∀ S : Finset (V n × Bool),
    let B := Finset.univ.filter (SameLift P x)
    let T := B \ S
    let mass := ((S.product T).filter (fun xy => LiftAdj G xy.1 xy.2)).card
    S ⊆ B →
      c * α * (n : ℝ) * ((min (CoreDegree G P x.1) (min S.card T.card) : ℕ) : ℝ) ≤
        Real.sqrt (P.r : ℝ) * (mass : ℝ)

def EdgePairs {n : ℕ} (G : SimpleGraph (V n)) : Finset (V n × V n) := by
  classical
  exact Finset.univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

def Budget {n : ℕ} (ε : ℝ) (P : Partition n) (G : SimpleGraph (V n))
    (F : Finset (V n)) (J : SimpleGraph (V n)) (extra : ℕ) : Prop := by
  classical
  exact J ≤ G ∧ ∃ jc : ℕ,
    (∀ u, (Finset.univ.filter (fun v => J.Adj u v ∧ Internal P u v)).card ≤ jc) ∧
    let jq := ((EdgePairs J).filter (fun e => ¬ Internal P e.1 e.2)).card
    ((F.card + extra + jc + jq : ℕ) : ℝ) ≤ ε * (n : ℝ)

def GoodEdge {n : ℕ} (G J : SimpleGraph (V n)) (F : Finset (V n)) (u v : V n) : Prop :=
  u ∉ F ∧ v ∉ F ∧ G.Adj u v ∧ ¬ J.Adj u v

def Colouring {n : ℕ} (G : SimpleGraph (V n)) (s : V n → Bool) : Prop :=
  ∀ u v, G.Adj u v → s u ≠ s v

def Sign (b : Bool) : ℤ := if b = true then 1 else -1

def Imbalance {n : ℕ} (F : Finset (V n)) (s : V n → Bool) : ℤ :=
  ∑ v : V n, if v ∈ F then 0 else Sign (s v)

structure Request (n k : ℕ) where
  order : Fin k → ℕ
  ends : Fin k → Option (V n × V n)

def Terminals {n k : ℕ} (R : Request n k) : List (V n) :=
  (List.ofFn R.ends).flatMap (fun z => match z with
    | none => []
    | some (u,v) => [u,v])

def EndpointSign {n k : ℕ} (R : Request n k) (s : V n → Bool) (i : Fin k) : ℤ :=
  match R.ends i with
  | none => 0
  | some (u,v) => Sign (s u) + Sign (s v)

def Compatible {n k : ℕ} (G : SimpleGraph (V n)) (F : Finset (V n))
    (L : ℕ) (R : Request n k) : Prop :=
  0 < k ∧ (∀ i, L ≤ R.order i) ∧ (∑ i, R.order i) + F.card = n ∧
    (Terminals R).Nodup ∧ (∀ v ∈ Terminals R, v ∉ F) ∧
    (∀ s : V n → Bool, Colouring G s →
      (∀ i, match R.ends i with
        | none => R.order i % 2 = 0
        | some (u,v) => (R.order i % 2 = 0 ↔ s u ≠ s v)) ∧
      (∑ i, EndpointSign R s i) = 2 * Imbalance F s)

def PhysicalPartition {n k : ℕ} (G J : SimpleGraph (V n)) (F : Finset (V n))
    (R : Request n k) : Prop :=
  ∃ W : (i : Fin k) → Fin (R.order i) → V n,
    Function.Injective (fun z : Sigma (fun i => Fin (R.order i)) => W z.1 z.2) ∧
    (∀ v, v ∉ F ↔ ∃ i j, W i j = v) ∧
    (∀ i (u v : Fin (R.order i)), u.val + 1 = v.val → GoodEdge G J F (W i u) (W i v)) ∧
    (∀ i, match R.ends i with
      | none => 3 ≤ R.order i ∧
          ∀ (u v : Fin (R.order i)), u.val + 1 = R.order i → v.val = 0 →
            GoodEdge G J F (W i u) (W i v)
      | some (a,b) => 2 ≤ R.order i ∧
          (∀ (u : Fin (R.order i)), u.val = 0 → W i u = a) ∧
          (∀ (v : Fin (R.order i)), v.val + 1 = R.order i → W i v = b))

def RoutesAt {n : ℕ} (ε : ℝ) (L : ℕ) (G : SimpleGraph (V n)) (P : Partition n) : Prop :=
  ∀ (F : Finset (V n)) (J : SimpleGraph (V n)), Budget ε P G F J 0 →
    ∀ (k : ℕ) (R : Request n k), Compatible G F L R → PhysicalPartition G J F R

abbrev EdgeIndex {h : ℕ} (H : SimpleGraph (V h)) := {e : V h × V h // e ∈ EdgePairs H}

def SubCompatible {n h : ℕ} (L : ℕ) (G : SimpleGraph (V n)) (H : SimpleGraph (V h))
    (F : Finset (V n)) (root : V h → V n) (len : V h × V h → ℕ) : Prop := by
  classical
  exact (EdgePairs H).Nonempty ∧ Function.Injective root ∧ (∀ u, root u ∉ F) ∧
    (∀ e ∈ EdgePairs H, L + 1 ≤ len e) ∧
    (∑ e ∈ EdgePairs H, (len e - 1)) + h + F.card = n ∧
    (∀ s : V n → Bool, Colouring G s →
      (∀ e ∈ EdgePairs H, len e % 2 = 0 ↔ s (root e.1) = s (root e.2)) ∧
      (∑ v : V h, ((H.degree v : ℤ) - 2) * Sign (s (root v))) = -2 * Imbalance F s)

def PhysicalSubdivision {n h : ℕ} (G J : SimpleGraph (V n)) (H : SimpleGraph (V h))
    (F : Finset (V n)) (root : V h → V n) (len : V h × V h → ℕ) : Prop :=
  ∃ W : (e : EdgeIndex H) → Fin (len e.val + 1) → V n,
    (∀ e, Function.Injective (W e)) ∧
    (∀ (e : EdgeIndex H) (i : Fin (len e.val + 1)), (i.val = 0 → W e i = root e.val.1) ∧
      (i.val = len e.val → W e i = root e.val.2)) ∧
    (∀ (e : EdgeIndex H) (i j : Fin (len e.val + 1)), i.val + 1 = j.val → GoodEdge G J F (W e i) (W e j)) ∧
    (∀ (e : EdgeIndex H) (i : Fin (len e.val + 1)), 0 < i.val → i.val < len e.val →
      ∀ u : V h, W e i ≠ root u) ∧
    (∀ (e f : EdgeIndex H) (i : Fin (len e.val + 1)) (j : Fin (len f.val + 1)),
      0 < i.val → i.val < len e.val → 0 < j.val → j.val < len f.val →
      W e i = W f j → e = f ∧ i.val = j.val) ∧
    (∀ v, v ∉ F ↔ (∃ u, root u = v) ∨
      ∃ (e : EdgeIndex H) (i : Fin (len e.val + 1)), 0 < i.val ∧ i.val < len e.val ∧ W e i = v)

def SubdivisionsAt {n : ℕ} (ε : ℝ) (L : ℕ) (G : SimpleGraph (V n)) (P : Partition n) : Prop :=
  ∀ (F : Finset (V n)) (J : SimpleGraph (V n)) (h : ℕ) (H : SimpleGraph (V h))
    (root : V h → V n) (len : V h × V h → ℕ),
    Budget ε P G F J h → SubCompatible L G H F root len →
      PhysicalSubdivision G J H F root len

def E12d : Prop :=
  ∀ α : ℝ, 0 < α → ∃ (ε : ℝ) (L N : ℕ), 0 < ε ∧ 3 ≤ L ∧
    ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host α G →
      ∃ P : Partition n, Admissible α G P ∧ RoutesAt ε L G P

def E17 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ (ε : ℝ) (L N : ℕ), 0 < ε ∧ 3 ≤ L ∧
    ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host α G →
      ∃ P : Partition n, Admissible α G P ∧ SubdivisionsAt ε L G P

/-- Uniform quantitative version. One partition serves both targets and is fixed
before all vertex faults, edge faults, component requests and root choices. -/
def E18Upper : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
    ∃ L N : ℕ, 3 ≤ L ∧ (L : ℝ) * α ^ 6 ≤ C ∧ (N : ℝ) * α ^ 6 ≤ C ∧
      ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host α G →
        ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α c G P ∧
          RoutesAt (c * α ^ 3) L G P ∧ SubdivisionsAt (c * α ^ 3) L G P

/-- For every integer threshold at most 2/α−2, arbitrarily large hosts fail
even a compatible fault-free request consisting of one path and one cycle. -/
def E18Lower : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ 2 / 5 → ∀ L : ℕ, (L : ℝ) ≤ 2 / α - 2 →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (V n), Host α G ∧
      (¬ ∃ s : V n → Bool, Colouring G s) ∧
      ∃ R : Request n 2, Compatible G ∅ L R ∧
        (∃ a b, R.ends 0 = some (a,b)) ∧ R.ends 1 = none ∧
        ¬ PhysicalPartition G (⊥ : SimpleGraph (V n)) ∅ R

end
end DenseVTSpanning

namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section

structure AnchorRequest (n k h : ℕ) where
  base : Request n k
  slot : Fin h ↪ Fin k
  root : Fin h → V n
  next : Equiv.Perm (Fin h)

variable {n k h : ℕ}

def anchorRow (ends : Option (V n × V n)) : List (V n) :=
  match ends with
  | none => []
  | some (u,v) => [u,v]

/-- Terminal data already fixed in the original request. The terminal at the
end of a gap is the following mark in the cyclic order. -/
def anchorOriginalRow (A : AnchorRequest n k h) (i : Fin k) : List (V n) :=
  if hi : ∃ j, A.slot j = i then [A.root (A.next hi.choose)]
  else anchorRow (A.base.ends i)

def anchorFixed (A : AnchorRequest n k h) : Finset (V n) :=
  Finset.univ.biUnion (fun i => (anchorOriginalRow A i).toFinset)

structure AnchorCompatible (G : SimpleGraph (V n)) (F : Finset (V n)) (L : ℕ)
    (A : AnchorRequest n k h) : Prop where
  positive : 0 < k
  minOrder : ∀ i, L ≤ A.base.order i
  total : (∑ i, A.base.order i) + F.card = n
  marked : ∀ j, A.base.ends (A.slot j) = none
  uniqueWithin : ∀ i, (anchorOriginalRow A i).Nodup
  uniqueAcross : ∀ i j, i ≠ j → (anchorOriginalRow A i).Disjoint (anchorOriginalRow A j)
  fixedSafe : ∀ v ∈ anchorFixed A, v ∉ F
  ordinaryParity : ∀ s, Colouring G s → ∀ i, (¬ ∃ j, A.slot j = i) →
    match A.base.ends i with
    | none => A.base.order i % 2 = 0
    | some (u,v) => (A.base.order i % 2 = 0 ↔ s u ≠ s v)
  markedParity : ∀ s, Colouring G s → ∀ j,
    A.base.order (A.slot j) % 2 = 0 ↔ s (A.root j) = s (A.root (A.next j))
  balance : ∀ s, Colouring G s → (∑ i, EndpointSign A.base s i) = 2 * Imbalance F s

def AnchorPhysicalPartition (G J : SimpleGraph (V n)) (F : Finset (V n))
    (A : AnchorRequest n k h) : Prop :=
  ∃ W : (i : Fin k) → Fin (A.base.order i) → V n,
    Function.Injective (fun z : (i : Fin k) × Fin (A.base.order i) => W z.1 z.2) ∧
    (∀ x, x ∉ F ↔ ∃ i j, W i j = x) ∧
    (∀ i (u v : Fin (A.base.order i)), u.val + 1 = v.val →
      GoodEdge G J F (W i u) (W i v)) ∧
    (∀ i, (¬ ∃ a, A.slot a = i) →
      match A.base.ends i with
      | none => 3 ≤ A.base.order i ∧
          ∀ (u v : Fin (A.base.order i)), u.val + 1 = A.base.order i → v.val = 0 →
            GoodEdge G J F (W i u) (W i v)
      | some (x,y) => 2 ≤ A.base.order i ∧
          (∀ (u : Fin (A.base.order i)), u.val = 0 → W i u = x) ∧
          (∀ (v : Fin (A.base.order i)), v.val + 1 = A.base.order i → W i v = y)) ∧
    (∀ a, 3 ≤ A.base.order (A.slot a) ∧
      (∀ (u : Fin (A.base.order (A.slot a))), u.val = 0 → W (A.slot a) u = A.root a) ∧
      ∀ (u : Fin (A.base.order (A.slot a))) (v : Fin (A.base.order (A.slot (A.next a)))),
        u.val + 1 = A.base.order (A.slot a) → v.val = 0 →
          GoodEdge G J F (W (A.slot a) u) (W (A.slot (A.next a)) v))

def AnchorRoutesAt {n : ℕ} (ε : ℝ) (L : ℕ) (G : SimpleGraph (V n)) (P : Partition n) : Prop :=
  ∀ (F : Finset (V n)) (J : SimpleGraph (V n)), Budget ε P G F J 0 →
    ∀ (k h : ℕ) (A : AnchorRequest n k h), AnchorCompatible G F L A →
      AnchorPhysicalPartition G J F A

def X06Anchored : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ 1/2 →
    ∃ L N : ℕ, 3 ≤ L ∧ (L:ℝ)*a^6 ≤ C ∧ (N:ℝ)*a^6 ≤ C ∧
      ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host a G →
        ∃ P : Partition n, Admissible a G P ∧ TruncatedCuts a c G P ∧
          RoutesAt (c*a^3) L G P ∧ AnchorRoutesAt (c*a^3) L G P

def ReviewPaths {n : ℕ} (G J : SimpleGraph (V n)) (F : Finset (V n)) (L : ℕ) : Prop :=
  ∀ a b : V n, a ≠ b → a ∉ F → b ∉ F → L ≤ n - F.card →
    (∀ s, Colouring G s → Sign (s a) + Sign (s b) = 2 * Imbalance F s) →
    PhysicalPartition G J F (⟨fun _ : Fin 1 => n - F.card, fun _ => some (a,b)⟩ : Request n 1)

def ReviewFactors {n : ℕ} (G J : SimpleGraph (V n)) (F : Finset (V n)) (L : ℕ) : Prop :=
  ∀ (k : ℕ) (orders : Fin k → ℕ), 0 < k → (∀ i, L ≤ orders i) →
    (∑ i, orders i) + F.card = n →
    (∀ s, Colouring G s → Imbalance F s = 0 ∧ ∀ i, orders i % 2 = 0) →
    PhysicalPartition G J F (⟨orders,fun _ => none⟩ : Request n k)

def ReviewUniform : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1/2 →
    ∃ L N : ℕ, 3 ≤ L ∧ (L:ℝ)*α^6 ≤ C ∧ (N:ℝ)*α^6 ≤ C ∧
      ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host α G →
      ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α c G P ∧
        RoutesAt (c*α^3) L G P ∧ SubdivisionsAt (c*α^3) L G P ∧
        AnchorRoutesAt (c*α^3) L G P ∧
        ∀ (F : Finset (V n)) (J : SimpleGraph (V n)), Budget (c*α^3) P G F J 0 →
          ReviewPaths G J F L ∧ ReviewFactors G J F L

theorem e12d_proof : E12d := by sorry

theorem e17_proof : E17 := by sorry

theorem e18Upper_proof : E18Upper := by sorry

theorem e18Lower_proof : E18Lower := by sorry

theorem x06_anchored : X06Anchored := by sorry

theorem anchorPhysical_exact_gaps {n k h : ℕ} {G J : SimpleGraph (V n)}
    {F : Finset (V n)} {A : AnchorRequest n k h}
    (cover : AnchorPhysicalPartition G J F A) :
    ∃ arc : (a : Fin h) → Fin (A.base.order (A.slot a) + 1) → V n,
      (∀ a u, u.val = 0 → arc a u = A.root a) ∧
      (∀ a u, u.val = A.base.order (A.slot a) → arc a u = A.root (A.next a)) ∧
      (∀ a u v, u.val + 1 = v.val → GoodEdge G J F (arc a u) (arc a v)) ∧
      Function.Injective (fun z : (a : Fin h) × Fin (A.base.order (A.slot a)) =>
        arc z.1 z.2.castSucc) := by sorry

theorem x06_short_odd_gaps_impossible (q s : ℕ) (hq : 5 ≤ q) (odd : q % 2 = 1)
    (hs : 2 ≤ s) :
    ∃ (G : SimpleGraph (V (q*s))) (u v : V (q*s)),
      Host (2/(q:ℝ)) G ∧ (¬ ∃ c, Colouring G c) ∧ u ≠ v ∧
      ∀ g : ℕ, g % 2 = 1 → g < q →
        ¬ ∃ w : Fin (g+1) → V (q*s), w 0 = u ∧ w (Fin.last g) = v ∧
          ∀ i j : Fin (g+1), i.val+1 = j.val → G.Adj (w i) (w j) := by sorry

theorem one_spanning_cycle_of_routes {n L d : ℕ} {ε : ℝ} {G : SimpleGraph (V n)}
    {P : Partition n} (route : RoutesAt ε L G P) (hε : 0 ≤ ε) (hn : 3 ≤ n)
    (room : L ≤ n) (hd : 0 < d) (reg : ∀ v, G.degree v = d) : G.IsHamiltonian := by sorry

theorem slA13_hamiltonian_five_sixths :
    ∃ (A : ℝ) (N : ℕ), 0 < A ∧ ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n →
      G.Connected → (∀ u v, ∃ e : Equiv.Perm (V n), IsAut G e ∧ e u=v) →
      (∀ u, A*(n : ℝ)^(5/6 : ℝ) ≤ G.degree u) → G.IsHamiltonian := by sorry

theorem review_global_fault_budget {n extra : ℕ} {ε : ℝ} (P : Partition n)
    {G J : SimpleGraph (V n)} (F : Finset (V n)) (sub : J ≤ G)
    (cost : ((F.card + extra + (EdgePairs J).card : ℕ) : ℝ) ≤ ε*n) :
    Budget ε P G F J extra := by sorry

theorem review_uniform : ReviewUniform := by sorry

theorem review_hamiltonian_all_orders :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (G : SimpleGraph (V n)), 0 < n →
      G.Connected → (∀ u v, ∃ e : Equiv.Perm (V n), IsAut G e ∧ e u=v) →
      (∀ u, B*(n : ℝ)^(5/6 : ℝ) ≤ G.degree u) → G.IsHamiltonian := by sorry

theorem review_isolated_survivor_obstruction {n k : ℕ}
    {G J : SimpleGraph (V n)} {F : Finset (V n)} {R : Request n k} {x : V n}
    (safe : x ∉ F) (isolated : ∀ y, G.Adj x y → y ∈ F)
    (orders : ∀ i, 2 ≤ R.order i) : ¬ PhysicalPartition G J F R := by sorry

theorem review_neighborhood_cycle_obstruction {n L : ℕ}
    (G J : SimpleGraph (V n)) (x : V n)
    (nonbip : ¬ ∃ s, Colouring G s) (long : L ≤ n - G.degree x)
    (enough : 3 ≤ n - G.degree x) :
    ∃ (F : Finset (V n)) (R : Request n 1), F = G.neighborFinset x ∧ F.card = G.degree x ∧ x ∉ F ∧
      R.ends 0 = none ∧ R.order 0 = n - G.degree x ∧ Compatible G F L R ∧
      ¬ PhysicalPartition G J F R := by sorry

theorem review_linear_fault_obstruction (α : ℝ) (ha : 0 < α) (small : α ≤ 2/5)
    (L N : ℕ) :
    ∃ (q s : ℕ) (G : SimpleGraph (V (q*s))) (x : V (q*s))
      (F : Finset (V (q*s))) (R : Request (q*s) 1),
      5 ≤ q ∧ q % 2 = 1 ∧ 2 ≤ s ∧ N ≤ q*s ∧
      Host α G ∧ (¬ ∃ c, Colouring G c) ∧ (∀ y, G.degree y = 2*s) ∧
      F = G.neighborFinset x ∧ F.card = 2*s ∧ x ∉ F ∧ α ≤ 2/(q:ℝ) ∧ 2/(q:ℝ) < α/(1-α) ∧
      R.ends 0 = none ∧ R.order 0 = q*s - 2*s ∧ Compatible G F L R ∧
      ¬ PhysicalPartition G ⊥ F R := by sorry

end
end DenseVTSpanning
