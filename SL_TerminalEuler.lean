module

public import SL_TerminalDartMerge

@[expose] public section
namespace DenseVTSpanning
open scoped BigOperators Classical
noncomputable section

variable {E B : Type*} [Fintype E] [DecidableEq E] [DecidableEq B]

def terminalBlockIndicator (b c : B) : ℕ := if b=c then 1 else 0

/-- A loop contributes both of its distinct physical terminal darts. -/
def terminalDartDegree (block : E × Bool → B) (b : B) : ℕ :=
  ∑ e : E, (terminalBlockIndicator (block (e,false)) b + terminalBlockIndicator (block (e,true)) b)

private theorem count_used_darts (block : E × Bool → B) (C : List (E × Bool))
    (hn : (C.map Prod.fst).Nodup) (b : B) :
    (C.map block).count b + (C.map (fun z => block (z.1,!z.2))).count b =
      ∑ e ∈ (C.map Prod.fst).toFinset, (terminalBlockIndicator (block (e,false)) b + terminalBlockIndicator (block (e,true)) b) := by
  induction C with
  | nil => simp
  | cons z t ih =>
    obtain ⟨e,s⟩ := z
    obtain ⟨he,hnd⟩ := List.nodup_cons.mp hn
    have hnot : e ∉ (t.map Prod.fst).toFinset := by simpa using he
    have hsum := ih hnd
    have count_cons (u : B) (l : List B) :
        (u :: l).count b = l.count b + terminalBlockIndicator u b := by
      by_cases heq : u = b
      · subst u
        simp [List.count_cons,terminalBlockIndicator,Nat.add_comm]
      · simp [List.count_cons,terminalBlockIndicator,heq,Ne.symm heq]
    cases s <;>
      simp only [List.map_cons,List.toFinset_cons,Finset.sum_insert hnot,
        Bool.not_false,Bool.not_true,count_cons] <;> omega

private theorem saturated_degree (block : E × Bool → B) (C : List (E × Bool))
    (hn : (C.map Prod.fst).Nodup) (b : B)
    (hsat : ∀ z, block z=b → z.1 ∈ C.map Prod.fst) :
    terminalDartDegree block b = (C.map block).count b + (C.map (fun z => block (z.1,!z.2))).count b := by
  rw [count_used_darts block C hn]
  symm
  unfold terminalDartDegree
  apply Finset.sum_subset (Finset.subset_univ _) 
  intro e _ he
  have hf : block (e,false) ≠ b := fun hh => he (List.mem_toFinset.mpr (hsat (e,false) hh))
  have ht : block (e,true) ≠ b := fun hh => he (List.mem_toFinset.mpr (hsat (e,true) hh))
  simp [terminalBlockIndicator,hf,ht]

/-- Every connected even system of physical connector types has a single
Euler ordering. The witness is oriented by its actual darts, has no repeated
connector ID, pairs only inside blocks and includes every connector. -/
theorem terminal_euler_order [Nonempty E] (block : E × Bool → B)
    (parity : ∀ b, Even (terminalDartDegree block b))
    (connected : ∀ P : B → Prop, (∀ e, P (block (e,false)) ↔ P (block (e,true))) →
      ∀ x y : E × Bool, P (block x) → P (block y)) :
    ∃ (root : E × Bool) (tail : List (E × Bool)),
      (root :: (tail ++ [root])).IsChain (terminalDartStep block) ∧
      ((root::tail).map Prod.fst).Nodup ∧ ∀ e : E, e ∈ (root::tail).map Prod.fst := by
  classical
  let good (n : ℕ) := ∃ (L : List (E × Bool)) (x y : E × Bool),
    L.head? = some x ∧ (L ++ [y]).IsChain (terminalDartStep block) ∧ (L.map Prod.fst).Nodup ∧ L.length=n
  let can := (Finset.range (Fintype.card E+1)).filter good
  let z₀ : E × Bool := (Classical.choice inferInstance,false)
  have one : good 1 := ⟨[z₀],z₀,(z₀.1,!z₀.2),rfl,List.isChain_pair.mpr rfl,List.nodup_singleton _,rfl⟩
  have live : can.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := Fintype.card_pos (α := E); omega),one⟩⟩
  obtain ⟨n,hn,best⟩ := Finset.exists_max_image can id live
  obtain ⟨L,first,last,head,steps,nod,len⟩ := (Finset.mem_filter.mp hn).2
  have longest (K : List (E × Bool)) (u v : E × Bool) (hh : K.head?=some u)
      (hc : (K ++ [v]).IsChain (terminalDartStep block)) (hk : (K.map Prod.fst).Nodup) : K.length ≤ n := by
    have hsz : K.length ≤ Fintype.card E := by
      have hc := Finset.card_le_univ (K.map Prod.fst).toFinset
      simpa only [List.toFinset_card_of_nodup hk,List.length_map] using hc
    exact best _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),K,u,v,hh,hc,hk,rfl⟩)
  have full (K : List (E × Bool)) (u v : E × Bool) (hh : K.head?=some u)
      (hc : (K ++ [v]).IsChain (terminalDartStep block)) (hk : (K.map Prod.fst).Nodup) (hl : K.length=n)
      (z : E × Bool) (hz : block z=block v) : z.1 ∈ K.map Prod.fst := by
    by_contra hne
    have c1 := terminal_dart_redirect block K v z hz.symm hc
    have c2 := (List.isChain_split (R := terminalDartStep block) (l₁ := K) (c := z)
      (l₂ := [(z.1,!z.2)])).mpr ⟨c1,List.isChain_pair.mpr rfl⟩
    have hv := longest (K++[z]) u (z.1,!z.2) (by simp [List.head?_append,hh])
      (by simpa only [List.append_assoc,List.singleton_append] using c2) (by
        rw [List.map_append]
        exact hk.append (List.nodup_singleton _) (List.disjoint_singleton.mpr hne))
    simp [hl] at hv
  cases L with
  | nil => simp at head
  | cons x t =>
    have hx : x=first := by simpa using head
    subst first
    let K := x::t
    have sat := full K x last rfl steps nod len
    have same : block last=block x := by
      by_contra he
      have cnt := saturated_degree block K nod (block last) sat
      have ends := terminal_dart_exits block x last t steps
      change terminalDartDegree block (block last) = _ + ((x::t).map _).count _ at cnt
      rw [ends] at cnt
      change terminalDartDegree block (block last) =
        ((x::t).map block).count (block last) + (t.map block ++ [block last]).count (block last) at cnt
      obtain ⟨k,hk⟩ := parity (block last)
      simp [List.count_append,List.count_cons,he,Ne.symm he] at cnt
      omega
    have closed := terminal_dart_redirect block K last x same steps
    let seen (b : B) := ∃ z ∈ K, block z=b
    have covered (z : E × Bool) (hs : seen (block z)) : z.1 ∈ K.map Prod.fst := by
      obtain ⟨w,hw,hb⟩ := hs
      obtain ⟨tail,perm,cyc⟩ := cycle_start_at_mark (terminalDartStep block) K x w rfl hw closed
      have used := full (w::tail) w w rfl cyc ((perm.map Prod.fst).nodup_iff.mpr nod)
        (perm.length_eq.trans len) z hb.symm
      exact (perm.map Prod.fst).mem_iff.mp used
    have both (e : E) (he : e ∈ K.map Prod.fst) : seen (block (e,false)) ∧ seen (block (e,true)) := by
      obtain ⟨⟨f,s⟩,hw,hf⟩ := List.mem_map.mp he
      change f=e at hf
      subst f
      have ent : seen (block (e,s)) := ⟨(e,s),hw,rfl⟩
      have hnext : block (e,!s) ∈ K.map (fun w => block (w.1,!w.2)) :=
        List.mem_map.mpr ⟨(e,s),hw,rfl⟩
      have visit : seen (block (e,!s)) := by
        change _ ∈ (x::t).map _ at hnext
        rw [terminal_dart_exits block x x t closed] at hnext
        have v : block (e,!s) ∈ K.map block := by
          rcases List.mem_append.mp hnext with h|h
          · exact List.mem_cons_of_mem _ h
          · rw [List.mem_singleton] at h
            rw [h]
            exact List.mem_cons_self
        exact List.mem_map.mp v
      cases s
      · exact ⟨ent,visit⟩
      · exact ⟨visit,ent⟩
    have invariant (e : E) : seen (block (e,false)) ↔ seen (block (e,true)) :=
      ⟨fun h => (both e (covered (e,false) h)).2, fun h => (both e (covered (e,true) h)).1⟩
    refine ⟨x,t,closed,nod,?_⟩
    intro e
    exact covered (e,false) (connected seen invariant x (e,false) ⟨x,List.mem_cons_self,rfl⟩)

end
end DenseVTSpanning

