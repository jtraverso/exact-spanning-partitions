module

public import SL_F03Statements

@[expose] public section
namespace DenseVTSpanning
open scoped Classical
noncomputable section
variable {n t : ℕ} {G : SimpleGraph (V n)}

/-- Original ends of one request, before any connector is chosen. -/
def requestEndList (R : Request n t) (i : Fin t) : List (V n) :=
  match R.ends i with
  | none => []
  | some (u,v) => [u,v]

theorem request_lists_flat (R : Request n t) :
    (List.ofFn (fun i : Fin t => i)).flatMap (requestEndList R) = Terminals R := by
  unfold Terminals requestEndList
  rw [show R.ends = R.ends ∘ (fun i : Fin t => i) from rfl, ← List.map_ofFn, List.flatMap_map]
  rfl

theorem request_end_lists_spec {L : ℕ} {F : Finset (V n)} {R : Request n t}
    (hR : Compatible G F L R) :
    (∀ i, (requestEndList R i).Nodup) ∧
    (∀ i j, i ≠ j → Disjoint (requestEndList R i).toFinset (requestEndList R j).toFinset) ∧
    ∀ i v, v ∈ requestEndList R i → v ∈ Terminals R ∧ v ∉ F := by
  have h := hR.2.2.2.1
  rw [← request_lists_flat, List.nodup_flatMap] at h
  have mem (i : Fin t) : i ∈ List.ofFn (fun j : Fin t => j) := List.mem_ofFn.mpr ⟨i,rfl⟩
  have hp := List.pairwise_ofFn.mp h.2
  refine ⟨fun i => h.1 i (mem i),?_,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact @hp i j hlt v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hw)
    · exact @hp j i hlt v (List.mem_toFinset.mp hw) (List.mem_toFinset.mp hv)
  · intro i v hv
    have ht : v ∈ Terminals R := by rw [← request_lists_flat]; exact List.mem_flatMap.mpr ⟨i,mem i,hv⟩
    exact ⟨ht,hR.2.2.2.2.1 v ht⟩

end
end DenseVTSpanning
