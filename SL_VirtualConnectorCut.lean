module

public import SL_LastPairLinkage

@[expose] public section
namespace DenseVTSpanning

open scoped Classical

/-- Root an undirected connector tour at the virtual edge in the required
orientation. Removing that first dart leaves each real connector exactly
once. This includes the empty tail of a one-block path. -/
theorem cut_virtual_connector_tour {E : Type*} [DecidableEq E]
    (step : E × Bool → E × Bool → Prop)
    (rev : ∀ u v : E × Bool, step u v → step (v.1,!v.2) (u.1,!u.2))
    (root : E × Bool) (rest : List (E × Bool))
    (hchain : (root :: (rest ++ [root])).IsChain step)
    (hsimple : ((root::rest).map Prod.fst).Nodup)
    (hcover : ∀ e : E, e ∈ (root::rest).map Prod.fst)
    (virtualEdge : E) (direction : Bool) :
    ∃ tail : List (E × Bool),
      ((virtualEdge,direction) :: (tail ++ [(virtualEdge,direction)])).IsChain step ∧
      (tail.map Prod.fst).Nodup ∧
      ∀ e : E, e ∈ tail.map Prod.fst ↔ e ≠ virtualEdge := by
  obtain ⟨⟨e,s⟩,hm,he⟩ := List.mem_map.mp (hcover virtualEdge)
  change e = virtualEdge at he
  subst e
  obtain ⟨T,hperm,hc⟩ := cycle_start_at_mark step (root::rest) root (virtualEdge,s)
    rfl hm hchain
  have hp := hperm.map Prod.fst
  have hnd : (virtualEdge :: T.map Prod.fst).Nodup := hp.nodup_iff.mpr hsimple
  have tailND := (List.nodup_cons.mp hnd).2
  have tailMem (e : E) : e ∈ T.map Prod.fst ↔ e ≠ virtualEdge := by
    constructor
    · intro hm he
      exact (List.nodup_cons.mp hnd).1 (he ▸ hm)
    · intro he
      have hall : e ∈ virtualEdge :: T.map Prod.fst := hp.mem_iff.mpr (hcover e)
      exact (List.mem_cons.mp hall).resolve_left he
  by_cases hs : s = direction
  · subst direction
    exact ⟨T,hc,tailND,tailMem⟩
  · have flipDir : (!s) = direction := by cases s <;> cases direction <;> simp_all
    let flip (u : E × Bool) := (u.1,!u.2)
    let U := T.reverse.map flip
    have hr : ((((virtualEdge,s) :: (T ++ [(virtualEdge,s)])).reverse).map flip).IsChain step := by
      apply (List.isChain_map flip).mpr
      apply List.isChain_reverse.mpr
      exact List.IsChain.imp (fun u v huv => rev u v huv) hc
    have hc' : ((virtualEdge,direction) :: (U ++ [(virtualEdge,direction)])).IsChain step := by
      simpa [U,flip,List.reverse_cons,List.reverse_append,List.map_append,flipDir] using hr
    have hm' : U.map Prod.fst = (T.map Prod.fst).reverse := by
      simp [U,flip,List.map_map,Function.comp_def]
    refine ⟨U,hc',?_,?_⟩
    · rw [hm']
      exact List.nodup_reverse.mpr tailND
    · intro e
      rw [hm',List.mem_reverse]
      exact tailMem e

end DenseVTSpanning
