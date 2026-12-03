module

public import SL_FreePoolDegrees

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section
variable {n : ℕ}

/-- Physical vertices whose b-lifts belong to the specified cover block. -/
def physicalSheet (P : Partition n) (x : V n × Bool) (b : Bool) : Finset (V n) :=
  Finset.univ.filter (fun v => SameLift P x (v,b))

/-- Every vertex on a given sheet of the lifted block has precisely the
opposite physical sheet as its set of eligible internal targets. -/
theorem physical_sheet_targets (P : Partition n) (x : V n × Bool) (b : Bool)
    (u : V n) (hu : u ∈ physicalSheet P x b) :
    coreTargets P u = physicalSheet P x (!b) := by
  have hx : SameLift P x (u,b) := (Finset.mem_filter.mp hu).2
  ext v
  simp only [physicalSheet,coreTargets,Finset.mem_filter,Finset.mem_univ,true_and]
  have hi : Internal P u v ↔ SameLift P (u,b) (v,!b) := by
    change (P.block u = P.block v ∧ (P.paired = true → P.side u ≠ P.side v)) ↔
      P.block u = P.block v ∧ (P.paired = true → (b = P.side u ↔ (!b) = P.side v))
    cases b <;> cases P.side u <;> cases P.side v <;> simp
  rw [hi]
  exact ⟨fun h => ⟨hx.1.trans h.1,fun hp => (hx.2 hp).trans (h.2 hp)⟩,
    fun h => ⟨hx.1.symm.trans h.1,fun hp => (hx.2 hp).symm.trans (h.2 hp)⟩⟩

/-- The rows and columns of these physical incidence sheets have exactly
the (uniform) internal degree. -/
theorem physical_sheet_degrees {k : ℕ} {G : SimpleGraph (V n)} (P : Partition n)
    (hdeg : ∀ u, CoreDegree G P u = k) (x : V n × Bool) (b : Bool)
    (u : V n) (hu : u ∈ physicalSheet P x b) :
    ((physicalSheet P x (!b)).filter (G.Adj u)).card = k := by
  rw [← physical_sheet_targets P x b u hu,← hdeg u]
  change ((coreTargets P u).filter (G.Adj u)).card =
    (Finset.univ.filter (fun v => G.Adj u v ∧ Internal P u v)).card
  apply congrArg Finset.card
  ext v
  simp only [coreTargets,Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_comm

theorem physical_sheet_card_eq {k : ℕ} {G : SimpleGraph (V n)} (P : Partition n)
    (hk : 0 < k) (hdeg : ∀ u, CoreDegree G P u = k) (x : V n × Bool) :
    (physicalSheet P x false).card = (physicalSheet P x true).card := by
  let w (u v : V n) : ℕ := if G.Adj u v then 1 else 0
  have count (b : Bool) :
      (∑ u ∈ physicalSheet P x b, ∑ v ∈ physicalSheet P x (!b), w u v) =
        (physicalSheet P x b).card * k := by
    calc
      _ = ∑ _u ∈ physicalSheet P x b, k := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [← physical_sheet_degrees P hdeg x b u hu]
        change (∑ v ∈ physicalSheet P x (!b), if G.Adj u v then (1:ℕ) else 0) = _
        rw [Finset.sum_boole]
        apply congrArg Finset.card
        ext v
        simp only [Finset.mem_filter]
      _ = _ := by simp
  have he : (physicalSheet P x false).card*k = (physicalSheet P x true).card*k := calc
    _ = ∑ u ∈ physicalSheet P x false, ∑ v ∈ physicalSheet P x true, w u v := (count false).symm
    _ = ∑ v ∈ physicalSheet P x true, ∑ u ∈ physicalSheet P x false, w u v := Finset.sum_comm
    _ = ∑ v ∈ physicalSheet P x true, ∑ u ∈ physicalSheet P x false, w v u :=
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by simp only [w,G.adj_comm u v]
    _ = _ := count true
  exact Nat.eq_of_mul_eq_mul_right hk he

/-- A single numerical budget per opposite sheet supplies the required
degree room for all source vertices and external anchors on this sheet. -/
theorem physical_sheet_room {I : Type*} [Fintype I] [DecidableEq I]
    (P : Partition n) (x : V n × Bool) (b : Bool) (e : I ↪ V n) (c : ℝ) (k : ℕ)
    (he : Finset.univ.map e ⊆ physicalSheet P x (!b))
    (hsize : 2*((((physicalSheet P x (!b)).card - Fintype.card I : ℕ) : ℝ)+c+1) ≤ k) :
    ∀ u ∈ physicalSheet P x b, physicalPoolRoom P u e c k := by
  intro u hu
  unfold physicalPoolRoom
  rw [physical_sheet_targets P x b u hu]
  refine ⟨he,?_⟩
  have h := Finset.card_sdiff_add_card_eq_card he
  simp only [Finset.card_map,Finset.card_univ] at h
  have h' : (physicalSheet P x (!b) \ Finset.univ.map e).card =
      (physicalSheet P x (!b)).card - Fintype.card I := by omega
  rwa [h']

end
end DenseVTSpanning
