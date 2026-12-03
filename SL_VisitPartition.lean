module

public import SL_DartPieceAssembly

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Every oriented dart is the source of exactly one local visit, including
the singleton tour. -/
theorem dart_visit_sources {D : Type*} (d z : D) (mid : List D) :
    (dartVisitPairs d mid z).map Prod.fst = d :: mid := by
  induction mid generalizing d with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons d) (ih e)

/-- The local router assigns each vertex to a unique visit. With a simple
tour, this gives both disjointness and the exact total of physical orders. -/
theorem visit_partition_order {D U : Type*} [DecidableEq U] (d z : D) (mid : List D)
    (tour : (d::mid).Nodup) (layer : Finset U) (p : D × D → List U)
    (simple : ∀ q ∈ dartVisitPairs d mid z, (p q).Nodup)
    (inside : ∀ q ∈ dartVisitPairs d mid z, ∀ v ∈ p q, v ∈ layer)
    (cover : ∀ v ∈ layer, ∃! q, q ∈ dartVisitPairs d mid z ∧ v ∈ p q) :
    (dartVisitPairs d mid z).Pairwise (fun q r => List.Disjoint (p q) (p r)) ∧
      ((dartVisitPairs d mid z).map (fun q => (p q).length)).sum = layer.card := by
  classical
  let Q := dartVisitPairs d mid z
  have hn : Q.Nodup := List.Nodup.of_map Prod.fst (by
    change ((dartVisitPairs d mid z).map Prod.fst).Nodup
    rwa [dart_visit_sources])
  have sep : Q.Pairwise (fun q r => List.Disjoint (p q) (p r)) := by
    apply List.Pairwise.imp_of_mem (p := hn)
    intro a b ha hb hab
    apply List.disjoint_left.mpr
    intro v h₁ h₂
    obtain ⟨w,_,hw⟩ := cover v (inside a ha v h₁)
    exact hab ((hw a ⟨ha,h₁⟩).trans (hw b ⟨hb,h₂⟩).symm)
  have hseq : (Q.flatMap p).Nodup := List.nodup_flatMap.mpr ⟨simple,sep⟩
  have hset : (Q.flatMap p).toFinset = layer := by
    ext v
    rw [List.mem_toFinset,List.mem_flatMap]
    refine ⟨fun ⟨q,hq,hv⟩ => inside q hq v hv,?_⟩
    intro hv
    obtain ⟨q,⟨hq,hv'⟩,_⟩ := cover v hv
    exact ⟨q,hq,hv'⟩
  refine ⟨sep,?_⟩
  rw [←hset,List.toFinset_card_of_nodup hseq,List.length_flatMap]

end
end DenseVTSpanning
