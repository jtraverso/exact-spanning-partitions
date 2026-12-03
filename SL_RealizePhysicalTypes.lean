module

public import SL_PhysicalConnectorTypes
public import SL_ConnectorLoads

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (V n)} {P : Partition n}

theorem physical_type_pair_injective (G : SimpleGraph (V n)) (P : Partition n) :
    Function.Injective (fun e : PhysicalConnectorType G P =>
      (physicalConnectorCell G P e false,physicalConnectorCell G P e true)) := by
  let E := Fintype.equivFin (Fin P.r × Bool)
  have distinct (e : EdgeIndex (encodedConnectorGraph G P)) :
      physicalConnectorCell G P (Sum.inl e) false ≠ physicalConnectorCell G P (Sum.inl e) true := by
    have he := (Finset.mem_filter.mp e.property).2.1
    exact fun h => he.ne (E.symm.injective h)
  intro e f h
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  rcases e with e|e <;> rcases f with f|f
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext (E.symm.injective hl) (E.symm.injective hr)))
  · exact False.elim (distinct e (hl.trans hr.symm))
  · exact False.elim (distinct f (hl.symm.trans hr))
  · exact congrArg Sum.inr (Subtype.ext hl)

/-- Realize any prescribed finite family of canonical physical edge types,
including arbitrary repetitions, as pairwise disjoint surviving edges of
the original graph. Only the largest multiplicity of a single type enters. -/
theorem realize_physical_connector_family {α : ℝ} (J : SimpleGraph (V n))
    (hG : Host α G) (hP : Admissible α G P) (F D : Finset (V n))
    {I : Type*} [Fintype I] (typ : I → PhysicalConnectorType G P) (B : ℕ)
    (mult : ∀ e, (Finset.univ.filter (fun i => typ i = e)).card ≤ B)
    (room : 2*(connectorCellCount P)^2 *
      (F.card+D.card+(connectorFaultEdges P J).card+4*connectorCellCount P*B) < n) :
    ∃ out : I × Bool ↪ V n,
      (∀ z, connectorCell P (out z) = physicalConnectorCell G P (typ z.1) z.2 ∧ out z ∉ F ∪ D) ∧
      ∀ i, GoodEdge G J F (out (i,false)) (out (i,true)) ∧ ¬ Internal P (out (i,false)) (out (i,true)) := by
  choose x y hx hy he hn using (physical_connector_type_supported G P)
  let req (z : I × Bool) := if z.2 then y (typ z.1) else x (typ z.1)
  have key (z : I × Bool) : connectorCell P (req z) = physicalConnectorCell G P (typ z.1) z.2 := by
    rcases z with ⟨i,b⟩
    cases b with
    | false => exact hx _
    | true => exact hy _
  have load (a b : Fin P.r × Bool) : connectorTypeLoad P req a b ≤ B := by
    let s := Finset.univ.filter (fun j : I => connectorCell P (req (j,false)) = a ∧
      connectorCell P (req (j,true)) = b)
    change s.card ≤ B
    by_cases hn : s.Nonempty
    · obtain ⟨j,hj⟩ := hn
      have pair (k : I) (hk : k ∈ s) : (physicalConnectorCell G P (typ k) false,
          physicalConnectorCell G P (typ k) true) = (a,b) := by
        obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hk).2
        exact Prod.ext ((key (k,false)).symm.trans hl) ((key (k,true)).symm.trans hr)
      apply (Finset.card_le_card ?_).trans (mult (typ j))
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,physical_type_pair_injective G P ((pair k hk).trans (pair j hj).symm)⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨out,hok,hgood⟩ := realize_bounded_connector_types hG hP F D req B
    (fun i => ⟨he (typ i),hn (typ i)⟩) load room
  exact ⟨out,fun z => ⟨(hok z).1.trans (key z),(hok z).2⟩,hgood⟩

/-- Connector occurrences remember their component, their physical type,
and the copy number within that component. -/
abbrev PhysicalConnectorCopies (G : SimpleGraph (V n)) (P : Partition n)
    {L : Type*} (z : L → PhysicalConnectorType G P → ℕ) :=
  Σ e : PhysicalConnectorType G P, Σ i : L, Fin (z i e)

/-- Integer demands from all components are realized together. The room
estimate uses the maximum column sum of the component-by-type demand table. -/
theorem realize_layer_connector_counts {α : ℝ} (J : SimpleGraph (V n))
    (hG : Host α G) (hP : Admissible α G P) (F D : Finset (V n))
    {L : Type*} [Fintype L] (z : L → PhysicalConnectorType G P → ℕ) (B : ℕ)
    (hB : ∀ e, ∑ i, z i e ≤ B)
    (room : 2*(connectorCellCount P)^2 *
      (F.card+D.card+(connectorFaultEdges P J).card+4*connectorCellCount P*B) < n) :
    ∃ out : PhysicalConnectorCopies G P z × Bool ↪ V n,
      (∀ w, connectorCell P (out w) = physicalConnectorCell G P w.1.1 w.2 ∧ out w ∉ F ∪ D) ∧
      ∀ j, GoodEdge G J F (out (j,false)) (out (j,true)) ∧ ¬ Internal P (out (j,false)) (out (j,true)) := by
  apply realize_physical_connector_family J hG hP F D (fun j : PhysicalConnectorCopies G P z => j.1) B _ room
  intro e
  let fiber := Finset.univ.filter (fun j : PhysicalConnectorCopies G P z => j.1=e)
  let inc (a : Σ i : L, Fin (z i e)) : PhysicalConnectorCopies G P z := ⟨e,a⟩
  have sub : fiber ⊆ Finset.univ.image inc := by
    rintro ⟨f,j⟩ hj
    have eq : f=e := (Finset.mem_filter.mp hj).2
    subst f
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  calc
    fiber.card ≤ (Finset.univ.image inc).card := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset (Σ i : L, Fin (z i e))).card := Finset.card_image_le
    _ = ∑ i, z i e := by simp [Fintype.card_sigma]
    _ ≤ B := hB e

end
end DenseVTSpanning
