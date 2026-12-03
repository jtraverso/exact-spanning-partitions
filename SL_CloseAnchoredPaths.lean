module

public import SL_F03Statements

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Keep the orders and close exactly the selected component indices. -/
def closeSelectedPaths {n k : ℕ} (R : Request n k) (S : Finset (Fin k)) : Request n k :=
  ⟨R.order, fun i => if i ∈ S then none else R.ends i⟩

/-- The frozen physical-partition predicate with its enumerating map explicit,
so that positions of anchors and the support of each component can be retained. -/
def PhysicalPartitionOn {n k : ℕ} (G J : SimpleGraph (V n)) (F : Finset (V n))
    (R : Request n k) (W : (i : Fin k) → Fin (R.order i) → V n) : Prop :=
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

theorem physicalPartition_iff_exists_on {n k : ℕ} (G J : SimpleGraph (V n))
    (F : Finset (V n)) (R : Request n k) :
    PhysicalPartition G J F R ↔ ∃ W, PhysicalPartitionOn G J F R W := Iff.rfl

/-- Close any selected paths along prescribed surviving edges from the last
endpoint back to the first. The order, every individual vertex position,
and hence all marked positions and all component supports are preserved. -/
theorem close_selected_paths_on {n k : ℕ} {G J : SimpleGraph (V n)} {F : Finset (V n)}
    {R : Request n k} {W : (i : Fin k) → Fin (R.order i) → V n} (S : Finset (Fin k))
    (hW : PhysicalPartitionOn G J F R W)
    (closing : ∀ i ∈ S, 3 ≤ R.order i ∧
      ∃ a b, R.ends i = some (a,b) ∧ GoodEdge G J F b a) :
    PhysicalPartitionOn G J F (closeSelectedPaths R S) W := by
  obtain ⟨inj, cov, step, ends⟩ := hW
  refine ⟨inj, cov, step, ?_⟩
  intro i
  by_cases hi : i ∈ S
  · obtain ⟨three, a, b, e, close⟩ := closing i hi
    have bounds := ends i
    rw [e] at bounds
    simp only [closeSelectedPaths, if_pos hi]
    refine ⟨three, ?_⟩
    intro u v last first
    rw [bounds.2.2 u last, bounds.2.1 v first]
    exact close
  · simpa only [closeSelectedPaths, if_neg hi] using ends i

/-- Closure on the frozen partition predicate, as used after routing an
anchored path to a designated closing neighbor. -/
theorem physicalPartition_close_selected_paths {n k : ℕ} {G J : SimpleGraph (V n)}
    {F : Finset (V n)} {R : Request n k} (S : Finset (Fin k))
    (hR : PhysicalPartition G J F R)
    (closing : ∀ i ∈ S, 3 ≤ R.order i ∧
      ∃ a b, R.ends i = some (a,b) ∧ GoodEdge G J F b a) :
    PhysicalPartition G J F (closeSelectedPaths R S) := by
  obtain ⟨W, witness⟩ := (physicalPartition_iff_exists_on G J F R).mp hR
  exact ⟨W, close_selected_paths_on S witness closing⟩

end
end DenseVTSpanning
