module

public import SL_PairedConnectorSupport

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

variable {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)} {P : Partition n}

def connectorGaugeColour (P : Partition n) (σ : Fin P.r → Bool) (u : V n) : Bool :=
  P.side u == σ (P.block u)

def connectorCellGauge (P : Partition n) (σ : Fin P.r → Bool) (c : Fin P.r × Bool) : Bool :=
  c.2 == σ c.1

private theorem crossing_bits {a b p q : Bool} (hab : a ≠ b) (hpq : p ≠ q) :
    (a = p ↔ b = q) := by cases a <;> cases b <;> cases p <;> cases q <;> simp_all

private theorem sumSigns_zero_iff (a b : Bool) : Sign a + Sign b = 0 ↔ a ≠ b := by
  cases a <;> cases b <;> norm_num [Sign]

/-- Connectivity inside each lifted class propagates the relative parity
between a proper physical colouring and the fine-side partition. -/
theorem paired_colouring_gauge (hP : Admissible α G P) (hp : P.paired = true)
    (s : V n → Bool) (hs : Colouring G s) : ∃ σ, ∀ u, s u = connectorGaugeColour P σ u := by
  choose rep hrep using hP.2.2.1
  let σ (i : Fin P.r) := (s (rep i) == P.side (rep i))
  have transport (a b : V n × Bool)
      (h : Relation.ReflTransGen (fun z w => SameLift P z w ∧ LiftAdj G z w) a b) :
      (s a.1 = a.2 ↔ s b.1 = b.2) := by
    induction h with
    | refl => exact Iff.rfl
    | tail _ edge ih => exact ih.trans (crossing_bits (hs _ _ edge.2.2) edge.2.1)
  refine ⟨σ,?_⟩
  intro u
  let v := rep (P.block u)
  have hb : P.block u = P.block v := (hrep _).symm
  have lift : SameLift P (u,P.side u) (v,P.side v) := ⟨hb,fun _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩
  have parity : (s u = P.side u ↔ s v = P.side v) := transport _ _ (hP.2.2.2.2.2.2 _ _ lift)
  change s u = (P.side u == (s v == P.side v))
  cases hu : s u <;> cases hsu : P.side u <;> cases hv : s v <;> cases hsv : P.side v <;> simp_all

private theorem cellGauge_at (hp : P.paired = true) (σ : Fin P.r → Bool) (u : V n) :
    connectorCellGauge P σ (connectorCell P u) = connectorGaugeColour P σ u := by
  simp [connectorCellGauge,connectorCell,connectorGaugeColour,hp]

/-- A gauge is a proper colouring exactly when all physical connector
columns have signed coordinate sum zero. This includes same-cell loops. -/
theorem connector_gauge_iff_zero_columns (hp : P.paired = true) (σ : Fin P.r → Bool) :
    Colouring G (connectorGaugeColour P σ) ↔ ∀ c d, connectorSupport G P c d →
      Sign (connectorCellGauge P σ c) + Sign (connectorCellGauge P σ d) = 0 := by
  constructor
  · rintro h c d ⟨u,v,rfl,rfl,he,_⟩
    rw [cellGauge_at hp,cellGauge_at hp,sumSigns_zero_iff]
    exact h u v he
  · intro h u v huv
    by_cases hi : Internal P u v
    · have hs := hi.2 hp
      have hb := hi.1
      unfold connectorGaugeColour
      rw [hb]
      cases hu : P.side u <;> cases hv : P.side v <;> cases σ (P.block v) <;> simp_all
    · have z := h _ _ ⟨u,v,rfl,rfl,huv,hi⟩
      rwa [cellGauge_at hp,cellGauge_at hp,sumSigns_zero_iff] at z

theorem paired_colouring_iff_balanced_support (hP : Admissible α G P) (hp : P.paired = true) :
    (∃ s, Colouring G s) ↔ ∃ σ, ∀ c d, connectorSupport G P c d →
      Sign (connectorCellGauge P σ c) + Sign (connectorCellGauge P σ d) = 0 := by
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨σ,hσ⟩ := paired_colouring_gauge hP hp s hs
    exact ⟨σ,(connector_gauge_iff_zero_columns hp σ).mp ((funext hσ) ▸ hs)⟩
  · rintro ⟨σ,hσ⟩
    exact ⟨_,(connector_gauge_iff_zero_columns hp σ).mpr hσ⟩

/-- In the nonbipartite case every gauge has an available physical column
of total +2 or -2. This is the exceptional column of the integral solver. -/
theorem nonbipartite_exceptional_connector (hp : P.paired = true) (hn : ¬ ∃ s, Colouring G s)
    (σ : Fin P.r → Bool) :
    ∃ c d, connectorSupport G P c d ∧
      (Sign (connectorCellGauge P σ c) + Sign (connectorCellGauge P σ d) = 2 ∨
       Sign (connectorCellGauge P σ c) + Sign (connectorCellGauge P σ d) = -2) := by
  have neg : ¬ (∀ c d, connectorSupport G P c d →
      Sign (connectorCellGauge P σ c) + Sign (connectorCellGauge P σ d) = 0) :=
    fun h => hn ⟨_,(connector_gauge_iff_zero_columns hp σ).mpr h⟩
  push_neg at neg
  obtain ⟨c,d,hs,hne⟩ := neg
  refine ⟨c,d,hs,?_⟩
  have nz (a b : Bool) (h : Sign a + Sign b ≠ 0) : Sign a + Sign b = 2 ∨ Sign a + Sign b = -2 := by
    cases a <;> cases b <;> norm_num [Sign] at *
  exact nz _ _ hne

end
end DenseVTSpanning
