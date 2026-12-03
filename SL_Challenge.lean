module

public import Mathlib

@[expose] public section

/-! Statement-only challenge for the dense vertex-transitive spanning-linkage project.
The host and target vertex sets are finite ordinals. All witnesses are physical
vertices and actual edges of the given host. This file asserts no theorem. -/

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
