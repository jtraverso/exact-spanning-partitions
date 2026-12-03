module

public import SL_TerminalEuler
public import SL_PhysicalConnectorTypes

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

/-- Forgetting the signs preserves parity of the actual connector incidences.
Every negative incident dart changes the signed sum by exactly two. -/
theorem terminal_degree_even_of_signed {E B : Type*} [Fintype E] [DecidableEq B]
    (block : E × Bool → B) (side : E × Bool → Bool) (b : B)
    (hs : Even (∑ e : E, quotientSignedColumn (fun e s => block (e,s)) (fun e s => Sign (side (e,s))) e b)) :
    Even (terminalDartDegree block b) := by
  let neg (e : E) (s : Bool) : ℤ := if b=block (e,s) ∧ side (e,s)=false then 1 else 0
  have one (e : E) (s : Bool) :
      (((if block (e,s)=b then 1 else 0 : ℕ)):ℤ) =
        (if b=block (e,s) then Sign (side (e,s)) else 0) + 2*neg e s := by
    by_cases he : block (e,s)=b
    · cases hs : side (e,s) <;> simp [he,hs,Sign,neg]
    · simp [he,Ne.symm he,neg]
  let S := ∑ e : E, quotientSignedColumn (fun e s => block (e,s)) (fun e s => Sign (side (e,s))) e b
  let N := ∑ e : E, (neg e false + neg e true)
  have eq : (terminalDartDegree block b : ℤ)=S+2*N := by
    simp only [terminalDartDegree,terminalBlockIndicator,Nat.cast_sum,Nat.cast_add,
      S,N,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [one e false,one e true]
    simp only [quotientSignedColumn]
    ring
  obtain ⟨k,hk⟩ := hs
  change S=k+k at hk
  exact (Int.even_coe_nat _).mp ⟨k+N,by linarith only [eq,hk]⟩

/-- Positive multiplicities of all supported connector types supply the
connectivity used by the terminal Euler order; extra original or auxiliary
darts can be present in the same edge family. -/
theorem physical_connector_darts_connected {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    {α : ℝ} (hG : Host α G) (hP : Admissible α G P) {E : Type*}
    (block : E × Bool → Fin P.r) (represented : ∀ t : PhysicalConnectorType G P,
      ∃ e : E, ∀ s, block (e,s) = physicalConnectorEnds G P t s) :
    ∀ Q : Fin P.r → Prop, (∀ e, Q (block (e,false)) ↔ Q (block (e,true))) →
      ∀ u v : E × Bool, Q (block u) → Q (block v) := by
  classical
  intro Q stable u v hu
  by_contra hv
  let S := Finset.univ.filter Q
  have inside (b : Fin P.r) : b ∈ S ↔ Q b := by simp [S]
  have proper : S ≠ Finset.univ := by
    intro h
    exact hv ((inside _).mp (by rw [h]; exact Finset.mem_univ _))
  obtain ⟨t,s,hs,hnot⟩ := physical_connector_cut_crossing hG hP (block u) S ((inside _).mpr hu) proper
  obtain ⟨e,he⟩ := represented t
  have good : Q (block (e,s)) := by rw [he s]; exact (inside _).mp hs
  have bad : ¬Q (block (e,!s)) := by
    intro h
    rw [he (!s)] at h
    exact hnot ((inside _).mpr h)
  cases s
  · exact bad ((stable e).mp good)
  · exact bad ((stable e).mpr good)

/-- The signed parity equation and the positive physical quotient support
directly give a single alternating terminal circuit on the chosen labels. -/
theorem physical_signed_terminal_order {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}
    {α : ℝ} (hG : Host α G) (hP : Admissible α G P) {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] (block : E × Bool → Fin P.r) (side : E × Bool → Bool)
    (represented : ∀ t : PhysicalConnectorType G P, ∃ e : E, ∀ s, block (e,s) = physicalConnectorEnds G P t s)
    (parity : ∀ b, Even (∑ e : E, quotientSignedColumn (fun e s => block (e,s))
      (fun e s => Sign (side (e,s))) e b)) :
    ∃ (root : E × Bool) (tail : List (E × Bool)),
      (root :: (tail ++ [root])).IsChain (terminalDartStep block) ∧
      ((root::tail).map Prod.fst).Nodup ∧ ∀ e : E, e ∈ (root::tail).map Prod.fst :=
  terminal_euler_order block (fun b => terminal_degree_even_of_signed block side b (parity b))
    (physical_connector_darts_connected hG hP block represented)

end
end DenseVTSpanning

