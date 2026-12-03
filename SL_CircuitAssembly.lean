module

public import SL_LayerAssembly

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Substitute the local vertex lists in their visit order. Each ordinary
connector joins the last vertex of one list to the first of the next.
The cut at the virtual edge gives the prescribed ends of a path. A cycle
uses its final physical closing edge, also for a single local piece. -/
theorem physicalPartition_of_ordered_local_paths {n k : ℕ}
    (G J : SimpleGraph (V n)) (F : Finset (V n)) (R : Request n k)
    (hsize : (∑ i, R.order i) + F.card = n)
    (layer : Fin k → Finset (V n))
    (hdis : ∀ i j, i ≠ j → Disjoint (layer i) (layer j))
    (hclean : ∀ i, Disjoint (layer i) F)
    (pieces : Fin k → List (List (V n))) (first last : Fin k → V n)
    (hnil : ∀ i, [] ∉ pieces i)
    (hlocal : ∀ i, ∀ p ∈ pieces i, p.IsChain (GoodEdge G J F) ∧ p.Nodup ∧
      ∀ v ∈ p, v ∈ layer i)
    (hsep : ∀ i, (pieces i).Pairwise List.Disjoint)
    (hjoin : ∀ i, (pieces i).IsChain (fun p q =>
      ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, GoodEdge G J F x y))
    (hquota : ∀ i, ((pieces i).map List.length).sum = R.order i)
    (hfirst : ∀ i, ∃ p ps, pieces i = p :: ps ∧ p.head? = some (first i))
    (hlast : ∀ i, ∃ ps p, pieces i = ps ++ [p] ∧ p.getLast? = some (last i))
    (hboundary : ∀ i, match R.ends i with
      | none => 3 ≤ R.order i ∧ GoodEdge G J F (last i) (first i)
      | some (a,b) => 2 ≤ R.order i ∧ first i = a ∧ last i = b) :
    PhysicalPartition G J F R := by
  classical
  let C (i : Fin k) := (pieces i).flatten
  have hlen (i) : (C i).length = R.order i := List.length_flatten.trans (hquota i)
  have chain (i) : (C i).IsChain (GoodEdge G J F) :=
    (List.isChain_flatten (hnil i)).mpr ⟨fun p hp => (hlocal i p hp).1, hjoin i⟩
  have nodup (i) : (C i).Nodup :=
    List.nodup_flatten.mpr ⟨fun p hp => (hlocal i p hp).2.1,hsep i⟩
  have inside (i) (v : V n) (hv : v ∈ C i) : v ∈ layer i := by
    obtain ⟨p,hp,hv'⟩ := List.mem_flatten.mp hv
    exact (hlocal i p hp).2.2 v hv'
  have firstEq (i) : (C i).head? = some (first i) := by
    obtain ⟨p,ps,he,hp⟩ := hfirst i
    have ne : p ≠ [] := by rintro rfl; simp at hp
    change (pieces i).flatten.head? = _
    rw [he,List.flatten_cons,List.head?_append_of_ne_nil _ ne]
    exact hp
  have lastEq (i) : (C i).getLast? = some (last i) := by
    obtain ⟨ps,p,he,hp⟩ := hlast i
    have ne : p ≠ [] := by rintro rfl; simp at hp
    change (pieces i).flatten.getLast? = _
    simp only [he,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
    rw [List.getLast?_append_of_ne_nil _ ne]
    exact hp
  let idx (i) : Fin (R.order i) → Fin (C i).length := Fin.cast (hlen i).symm
  let path (i) : Fin (R.order i) ↪ (layer i) :=
    ⟨fun u => ⟨(C i).get (idx i u),inside i _ (List.get_mem _ _)⟩, by
      intro u v he
      have hj := (nodup i).injective_get (congrArg Subtype.val he)
      have hval := congrArg (fun w : Fin (C i).length => w.val) hj
      exact Fin.ext hval⟩
  have atFirst (i) (u : Fin (R.order i)) (hu : u.val = 0) :
      (path i u).val = first i := by
    have eq := firstEq i
    have bound := (idx i u).isLt
    change u.val < (C i).length at bound
    rw [List.head?_eq_getElem?,← hu,List.getElem?_eq_getElem bound] at eq
    exact Option.some.inj eq
  have atLast (i) (u : Fin (R.order i)) (hu : u.val + 1 = R.order i) :
      (path i u).val = last i := by
    have eq := lastEq i
    have bound := (idx i u).isLt
    change u.val < (C i).length at bound
    have hl : (C i).length-1 = u.val := by rw [hlen i]; omega
    rw [List.getLast?_eq_getElem?,hl,List.getElem?_eq_getElem bound] at eq
    exact Option.some.inj eq
  apply physicalPartition_of_disjoint_layers G J F R hsize layer hdis hclean path
  · intro i u v huv
    have hlt : u.val+1 < (C i).length := by rw [huv,hlen i]; exact v.isLt
    have he : (⟨u.val+1,hlt⟩ : Fin (C i).length) = idx i v := Fin.ext huv
    change GoodEdge G J F ((C i).get (idx i u)) ((C i).get (idx i v))
    rw [← he]
    exact List.isChain_iff_getElem.mp (chain i) u.val hlt
  · intro i
    have hb := hboundary i
    cases he : R.ends i with
    | none =>
      rw [he] at hb
      refine ⟨hb.1,fun u v hu hv => ?_⟩
      simpa only [atLast i u hu,atFirst i v hv] using hb.2
    | some ab =>
      obtain ⟨a,b⟩ := ab
      rw [he] at hb
      exact ⟨hb.1,fun u hu => (atFirst i u hu).trans hb.2.1,
        fun v hv => (atLast i v hv).trans hb.2.2⟩

end
end DenseVTSpanning
