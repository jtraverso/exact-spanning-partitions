module

public import SL_F03Statements

@[expose] public section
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

end
end DenseVTSpanning
