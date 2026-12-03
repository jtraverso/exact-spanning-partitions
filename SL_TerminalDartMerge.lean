module

public import SL_LastPairLinkage

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
variable {E B : Type*}

/-- A dart specifies the end at which its connector is entered. Its opposite
end and the next entry form a legal local pair exactly within a common block. -/
def terminalDartStep (block : E × Bool → B) (p q : E × Bool) : Prop :=
  block (p.1,!p.2) = block q

/-- The exit block of each traversed connector is the entry block of
the following one, including the specified closing entry. -/
theorem terminal_dart_exits (block : E × Bool → B) (x y : E × Bool) (tail : List (E × Bool))
    (hc : (x :: (tail ++ [y])).IsChain (terminalDartStep block)) :
    (x :: tail).map (fun d => block (d.1,!d.2)) = tail.map block ++ [block y] := by
  induction tail generalizing x with
  | nil =>
    have he : terminalDartStep block x y := List.isChain_pair.mp hc
    exact congrArg (fun b => [b]) he
  | cons z t ih =>
    obtain ⟨hx,hrest⟩ := List.isChain_cons_cons.mp hc
    exact congrArg₂ List.cons hx (ih z hrest)

/-- Deleting a closed circuit preserves local degree parity: within the
deleted connectors every block occurs equally often as an entry and exit. -/
theorem closed_terminal_dart_counts [DecidableEq B] (block : E × Bool → B) (x : E × Bool)
    (tail : List (E × Bool)) (hc : (x :: (tail ++ [x])).IsChain (terminalDartStep block)) (b : B) :
    ((x::tail).map (fun d => block (d.1,!d.2))).count b = ((x::tail).map block).count b := by
  rw [terminal_dart_exits block x x tail hc]
  have hp : (tail.map block ++ [block x]).Perm ([block x] ++ tail.map block) := List.perm_append_comm
  exact hp.count_eq b

theorem terminal_dart_redirect (block : E × Bool → B) (C : List (E × Bool)) (x y : E × Bool)
    (he : block x = block y) (hc : (C ++ [x]).IsChain (terminalDartStep block)) :
    (C ++ [y]).IsChain (terminalDartStep block) := by
  obtain ⟨hpre,_,hlast⟩ := List.isChain_append.mp hc
  apply hpre.append (List.isChain_singleton _)
  intro a ha b hb
  have e : y=b := by simpa using hb
  subst b
  exact Eq.trans (hlast a ha x (by simp)) he

/-- At a common block switch the two incoming local pairs between two
otherwise disjoint alternating circuits. The merged circuit uses each old
connector once in its original orientation, including singleton circuits. -/
theorem merge_terminal_dart_circuits [DecidableEq E] (block : E × Bool → B)
    (C D : List (E × Bool)) (startC startD x y : E × Bool)
    (hC : C.head? = some startC) (hD : D.head? = some startD)
    (hc : (C ++ [startC]).IsChain (terminalDartStep block))
    (hd : (D ++ [startD]).IsChain (terminalDartStep block))
    (hx : x ∈ C) (hy : y ∈ D) (same : block x = block y)
    (hnc : (C.map Prod.fst).Nodup) (hnd : (D.map Prod.fst).Nodup)
    (sep : List.Disjoint (C.map Prod.fst) (D.map Prod.fst)) :
    ∃ t : List (E × Bool), (x :: t).Perm (C ++ D) ∧
      (x :: (t ++ [x])).IsChain (terminalDartStep block) ∧ ((x :: t).map Prod.fst).Nodup := by
  obtain ⟨P,pC,cC⟩ := cycle_start_at_mark (terminalDartStep block) C startC x hC hx hc
  obtain ⟨Q,pD,cD⟩ := cycle_start_at_mark (terminalDartStep block) D startD y hD hy hd
  let t := P ++ (y :: Q)
  have hp : (x :: t).Perm (C ++ D) := pC.append pD
  have first := terminal_dart_redirect block (x::P) x y same cC
  have second := terminal_dart_redirect block (y::Q) y x same.symm cD
  have full := (List.isChain_split (R := terminalDartStep block) (l₁ := x :: P)
    (c := y) (l₂ := Q ++ [x])).mpr ⟨first,second⟩
  refine ⟨t,hp,?_,(hp.map Prod.fst).nodup_iff.mpr ?_⟩
  · simpa only [t,List.cons_append,List.append_assoc] using full
  · simpa only [List.map_append] using hnc.append hnd sep


/-- A connected family of edge-disjoint alternating circuits admits one
terminal circuit. The cut condition expresses connectivity by a common
physical block, and works even when some connectors have both ends there. -/
theorem join_connected_terminal_circuits {I : Type*} [Fintype I] [Nonempty I]
    [DecidableEq E] (block : E × Bool → B) (C : I → List (E × Bool)) (start : I → E × Bool)
    (head : ∀ i, (C i).head? = some (start i))
    (chain : ∀ i, (C i ++ [start i]).IsChain (terminalDartStep block))
    (simple : ∀ i, ((C i).map Prod.fst).Nodup)
    (disjoint : ∀ i j, i ≠ j → List.Disjoint ((C i).map Prod.fst) ((C j).map Prod.fst))
    (connected : ∀ S : Finset I, S.Nonempty → S ≠ Finset.univ →
      ∃ i ∈ S, ∃ j ∉ S, ∃ x ∈ C i, ∃ y ∈ C j, block x=block y) :
    ∃ (root : E × Bool) (tail : List (E × Bool)),
      (root :: (tail ++ [root])).IsChain (terminalDartStep block) ∧
      ((root::tail).map Prod.fst).Nodup ∧ ∀ z, z ∈ root :: tail ↔ ∃ i, z ∈ C i := by
  classical
  let good (S : Finset I) := S.Nonempty ∧ ∃ (K : List (E × Bool)) (r : E × Bool),
    K.head? = some r ∧ (K ++ [r]).IsChain (terminalDartStep block) ∧
      (K.map Prod.fst).Nodup ∧ ∀ z, z ∈ K ↔ ∃ i ∈ S, z ∈ C i
  let can := Finset.univ.filter good
  let i₀ : I := Classical.choice inferInstance
  have unit : good {i₀} := ⟨Finset.singleton_nonempty _,C i₀,start i₀,head i₀,
    chain i₀,simple i₀,by simp⟩
  have nonempty : can.Nonempty := ⟨{i₀},Finset.mem_filter.mpr ⟨Finset.mem_univ _,unit⟩⟩
  obtain ⟨S,hs,hmax⟩ := Finset.exists_max_image can Finset.card nonempty
  obtain ⟨hS,K,r,hr,hc,hn,hm⟩ := (Finset.mem_filter.mp hs).2
  have all : S=Finset.univ := by
    by_contra hne
    obtain ⟨i,hi,j,hj,x,hx,y,hy,hxy⟩ := connected S hS hne
    have sep : List.Disjoint (K.map Prod.fst) ((C j).map Prod.fst) := by
      apply List.disjoint_left.mpr
      intro e he he'
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
      obtain ⟨a,ha,az⟩ := (hm z).mp hz
      have hne : a≠j := fun hh => hj (hh ▸ ha)
      exact List.disjoint_left.mp (disjoint a j hne) (List.mem_map.mpr ⟨z,az,rfl⟩) he'
    obtain ⟨t,hperm,hchain,hnodup⟩ := merge_terminal_dart_circuits block K (C j) r (start j) x y
      hr (head j) hc (chain j) ((hm x).mpr ⟨i,hi,hx⟩) hy hxy hn (simple j) sep
    have ins : good (insert j S) := by
      refine ⟨Finset.insert_nonempty _ _,x::t,x,rfl,hchain,hnodup,?_⟩
      intro z
      rw [hperm.mem_iff,List.mem_append,hm]
      constructor
      · rintro (⟨i,hi,hi'⟩|hz)
        · exact ⟨i,Finset.mem_insert_of_mem hi,hi'⟩
        · exact ⟨j,Finset.mem_insert_self _ _,hz⟩
      · rintro ⟨i,hi,hi'⟩
        rcases Finset.mem_insert.mp hi with he|hi
        · exact Or.inr (he ▸ hi')
        · exact Or.inl ⟨i,hi,hi'⟩
    have hle := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ins⟩)
    rw [Finset.card_insert_of_notMem hj] at hle
    omega
  cases K with
  | nil => simp at hr
  | cons v t =>
    have hvr : v=r := by simpa using hr
    subst r
    exact ⟨v,t,hc,hn,fun z => by simpa only [all,Finset.mem_univ,true_and] using hm z⟩

end DenseVTSpanning

