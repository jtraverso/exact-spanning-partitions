module

public import SL_PhysicalConnector
public import SL_Incidence

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)} {P : Partition n}

/-- Both fine cells of every paired block occur in the host. -/
theorem paired_connectorCell_surjective (hP : Admissible α G P) (hp : P.paired = true) :
    Function.Surjective (connectorCell P) := by
  rintro ⟨i,b⟩
  obtain ⟨v,hv⟩ := hP.2.2.1 i
  let side (c : Bool) := Finset.univ.filter (fun u => P.block u = i ∧ P.side u = c)
  have bal : (side true).card = (side false).card := hP.2.2.2.2.1 hp i
  have pos : 0 < (side (P.side v)).card := Finset.card_pos.mpr
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,rfl⟩⟩
  have pos' : 0 < (side b).card := by
    cases hb : P.side v <;> rw [hb] at pos <;> cases b <;> omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp pos'
  obtain ⟨hblock,hside⟩ := (Finset.mem_filter.mp hu).2
  exact ⟨u,by simp [connectorCell,hp,hblock,hside]⟩

def connectorSupport (G : SimpleGraph (V n)) (P : Partition n) (a b : Fin P.r × Bool) : Prop :=
  ∃ u v, connectorCell P u = a ∧ connectorCell P v = b ∧ G.Adj u v ∧ ¬ Internal P u v

private theorem support_symm {a b : Fin P.r × Bool} : connectorSupport G P a b → connectorSupport G P b a := by
  rintro ⟨u,v,hu,hv,he,hni⟩
  exact ⟨v,u,hv,hu,he.symm,fun h => hni ⟨h.1.symm,fun hp => Ne.symm (h.2 hp)⟩⟩

private theorem autInternal (hP : Admissible α G P) {e : Equiv.Perm (V n)} (he : IsAut G e)
    (u v : V n) : Internal P (e u) (e v) ↔ Internal P u v := by
  have h := hP.2.2.2.1 e he u v
  exact ⟨fun ⟨hb,hs⟩ => ⟨h.1.mp hb,fun hp heq => hs hp ((h.2 hp (h.1.mp hb)).mpr heq)⟩,
    fun ⟨hb,hs⟩ => ⟨h.1.mpr hb,fun hp heq => hs hp ((h.2 hp hb).mp heq)⟩⟩

/-- The quotient action on actual paired fine cells is transitive and
preserves the entire connector support, including same-cell loops. -/
theorem paired_support_transitive (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (a b : Fin P.r × Bool) :
    ∃ E : Equiv.Perm (Fin P.r × Bool), E a = b ∧ ∀ c d,
      connectorSupport G P (E c) (E d) ↔ connectorSupport G P c d := by
  have sur := paired_connectorCell_surjective hP hp
  choose rep hrep using sur
  obtain ⟨e,he,hab⟩ := hG.2.1 (rep a) (rep b)
  let f (c) := connectorCell P (e (rep c))
  have comm (w) : f (connectorCell P w) = connectorCell P (e w) :=
    (connectorCell_invariant hP he _ _).mpr (hrep _)
  have inj : Function.Injective f := by
    intro c d h
    simpa only [hrep] using (connectorCell_invariant hP he _ _).mp h
  have surj : Function.Surjective f := by
    intro c
    refine ⟨connectorCell P (e.symm (rep c)),?_⟩
    rw [comm,e.apply_symm_apply,hrep]
  let E := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨E,?_,?_⟩
  · change connectorCell P (e (rep a)) = b
    rw [hab,hrep]
  · intro c d
    constructor
    · rintro ⟨u,v,hu,hv,hxy,hni⟩
      have cell (w) (z) (hw : connectorCell P w = E z) : connectorCell P (e.symm w) = z := by
        apply inj
        rw [comm,e.apply_symm_apply]
        exact hw
      exact ⟨e.symm u,e.symm v,cell _ _ hu,cell _ _ hv,
        (he _ _).mp (by simpa only [e.apply_symm_apply] using hxy),
        fun h => hni (by simpa only [e.apply_symm_apply] using (autInternal hP he _ _).mpr h)⟩
    · rintro ⟨u,v,hu,hv,hxy,hni⟩
      exact ⟨e u,e v,(comm u).symm.trans (congrArg f hu),(comm v).symm.trans (congrArg f hv),
        (he _ _).mpr hxy,fun h => hni ((autInternal hP he u v).mp h)⟩

/-- A loop contributes twice to the number of endpoint incidences of the
unordered connector types at a cell. Every nonloop neighbor contributes once. -/
def connectorValence (G : SimpleGraph (V n)) (P : Partition n) (a : Fin P.r × Bool) : ℕ :=
  (Finset.univ.filter (fun b => b ≠ a ∧ connectorSupport G P a b)).card +
    if connectorSupport G P a a then 2 else 0

theorem paired_connector_valence (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true)
    (a b : Fin P.r × Bool) : connectorValence G P a = connectorValence G P b := by
  obtain ⟨E,hab,hs⟩ := paired_support_transitive hG hP hp a b
  subst b
  unfold connectorValence
  rw [hs]
  congr 1
  apply Finset.card_bij (fun c _ => E c)
  · intro c hc
    obtain ⟨hne,hcs⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hne (E.injective h),(hs a c).mpr hcs⟩
  · intro c _ d _ he
    exact E.injective he
  · intro d hd
    obtain ⟨hne,hcs⟩ := (Finset.mem_filter.mp hd).2
    refine ⟨E.symm d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,(hs a _).mp ?_⟩,E.apply_symm_apply _⟩
    · intro he
      exact hne ((E.apply_symm_apply d).symm.trans (congrArg E he))
    · simpa only [E.apply_symm_apply] using hcs

/-- The all-ones vector of physical unordered connector types contributes
zero signed endpoint incidence in each block, with loop multiplicity two. -/
theorem paired_connector_valence_balance (hG : Host α G) (hP : Admissible α G P)
    (hp : P.paired = true) (i : Fin P.r) :
    (∑ b : Bool, Sign b * (connectorValence G P (i,b) : ℤ)) = 0 := by
  have h := paired_connector_valence hG hP hp (i,false) (i,true)
  simp [Sign,h]

end
end DenseVTSpanning
