module

public import SL_SignedConnectorKernel
public import SL_CoarseConnectorTree
public import SL_QuotientColumns

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

def physicalConnectorLoops (G : SimpleGraph (V n)) (P : Partition n) :=
  Finset.univ.filter (fun c : Fin P.r × Bool => connectorSupport G P c c)

/-- Every unordered pair of different supported cells appears just once.
An available same-cell type also appears once. -/
abbrev PhysicalConnectorType (G : SimpleGraph (V n)) (P : Partition n) :=
  EdgeIndex (encodedConnectorGraph G P) ⊕ ↥(physicalConnectorLoops G P)

def physicalConnectorCell (G : SimpleGraph (V n)) (P : Partition n) :
    PhysicalConnectorType G P → Bool → Fin P.r × Bool
  | Sum.inl e, b => if b then (Fintype.equivFin _).symm e.val.2 else (Fintype.equivFin _).symm e.val.1
  | Sum.inr c, _ => c.val

def physicalConnectorEnds (G : SimpleGraph (V n)) (P : Partition n)
    (e : PhysicalConnectorType G P) (b : Bool) := (physicalConnectorCell G P e b).1

def physicalConnectorSigns (G : SimpleGraph (V n)) (P : Partition n)
    (e : PhysicalConnectorType G P) (b : Bool) := Sign (physicalConnectorCell G P e b).2

theorem physical_connector_type_supported (G : SimpleGraph (V n)) (P : Partition n)
    (e : PhysicalConnectorType G P) :
    connectorSupport G P (physicalConnectorCell G P e false) (physicalConnectorCell G P e true) := by
  rcases e with e|c
  · have h : (encodedConnectorGraph G P).Adj e.val.1 e.val.2 := (Finset.mem_filter.mp e.property).2.2
    exact h.2
  · exact (Finset.mem_filter.mp c.property).2

theorem physical_connector_type_of_support (G : SimpleGraph (V n)) (P : Partition n)
    {c d : Fin P.r × Bool} (hs : connectorSupport G P c d) :
    ∃ e : PhysicalConnectorType G P, ∃ b, physicalConnectorCell G P e b = c ∧
      physicalConnectorCell G P e (!b) = d := by
  let E := Fintype.equivFin (Fin P.r × Bool)
  have ordered {a b} (hlt : E a < E b) (hab : connectorSupport G P a b) :
      ∃ e : PhysicalConnectorType G P, physicalConnectorCell G P e false = a ∧ physicalConnectorCell G P e true = b := by
    let uv := (E a,E b)
    have hedge : (encodedConnectorGraph G P).Adj uv.1 uv.2 :=
      ⟨hlt.ne.symm,by
        change connectorSupport G P (E.symm (E a)) (E.symm (E b))
        simpa only [E.symm_apply_apply] using hab⟩
    have hm : uv ∈ EdgePairs (encodedConnectorGraph G P) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,hedge⟩
    exact ⟨Sum.inl ⟨uv,hm⟩,E.symm_apply_apply a,E.symm_apply_apply b⟩
  rcases lt_trichotomy (E c) (E d) with h|h|h
  · obtain ⟨e,hc,hd⟩ := ordered h hs
    exact ⟨e,false,hc,hd⟩
  · have eq : c=d := E.injective h
    subst d
    exact ⟨Sum.inr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩,false,rfl,rfl⟩
  · obtain ⟨x,y,hx,hy,he,hn⟩ := hs
    have rev : connectorSupport G P d c :=
      ⟨y,x,hy,hx,he.symm,fun q => hn ⟨q.1.symm,fun hp => Ne.symm (q.2 hp)⟩⟩
    obtain ⟨e,hd,hc⟩ := ordered h rev
    exact ⟨e,true,hc,hd⟩

theorem physical_connector_columns_sum_zero {α : ℝ} {G : SimpleGraph (V n)} {P : Partition n}
    (hG : Host α G) (hP : Admissible α G P) (hp : P.paired = true) (i : Fin P.r) :
    ∑ e : PhysicalConnectorType G P,
      quotientSignedColumn (physicalConnectorEnds G P) (physicalConnectorSigns G P) e i = 0 := by
  let E := Fintype.equivFin (Fin P.r × Bool)
  let H := encodedConnectorGraph G P
  let w (c : Fin P.r × Bool) := if c.1 = i then Sign c.2 else 0
  have k := physical_connector_unit_kernel hG hP hp i
  change (∑ e ∈ EdgePairs H, (w (E.symm e.1)+w (E.symm e.2))) +
    (∑ c, if connectorSupport G P c c then 2*w c else 0) = 0 at k
  rw [Fintype.sum_sum_type]
  have edge (e : EdgeIndex H) : quotientSignedColumn (physicalConnectorEnds G P) (physicalConnectorSigns G P) (Sum.inl e) i =
      w (E.symm e.val.1) + w (E.symm e.val.2) := by
    simp [quotientSignedColumn,physicalConnectorEnds,physicalConnectorSigns,physicalConnectorCell,w,E,eq_comm]
  have loop (e : ↥(physicalConnectorLoops G P)) : quotientSignedColumn (physicalConnectorEnds G P)
      (physicalConnectorSigns G P) (Sum.inr e) i = 2*w e.val := by
    by_cases eq : i = e.val.1 <;> simp [quotientSignedColumn,physicalConnectorEnds,physicalConnectorSigns,physicalConnectorCell,w,eq,eq_comm,two_mul]
  simp_rw [edge,loop]
  rw [Finset.sum_coe_sort (EdgePairs H) (fun e => w (E.symm e.1)+w (E.symm e.2)),
    Finset.sum_coe_sort (physicalConnectorLoops G P) (fun c => 2*w c)]
  simpa only [physicalConnectorLoops,Finset.sum_filter] using k

/-- The support of the true connector columns crosses every proper coarse
cut containing a specified root, in either endpoint orientation. -/
theorem physical_connector_cut_crossing {α : ℝ} {G : SimpleGraph (V n)} {P : Partition n}
    (hG : Host α G) (hP : Admissible α G P) (o : Fin P.r) (S : Finset (Fin P.r))
    (ho : o ∈ S) (hS : S ≠ Finset.univ) :
    ∃ e : PhysicalConnectorType G P, ∃ b, physicalConnectorEnds G P e b ∈ S ∧
      physicalConnectorEnds G P e (!b) ∉ S := by
  let K := coarseConnectorGraph G P
  obtain ⟨q,hq⟩ : ∃ q, q ∉ S := by
    by_contra! all
    exact hS (Finset.eq_univ_of_forall all)
  have crosses : ∃ a ∈ S, ∃ b ∉ S, K.Adj a b := by
    by_contra h
    have keep {a b} (w : K.Walk a b) : a ∈ S → b ∈ S := by
      induction w with
      | nil => exact id
      | cons he _ ih =>
        intro ha
        apply ih
        by_contra hb
        exact h ⟨_,ha,_,hb,he⟩
    obtain ⟨w⟩ := (coarse_connector_connected hG hP).preconnected o q
    exact hq (keep w ho)
  obtain ⟨a,ha,b,hb,hn,x,y,hx,hy,he⟩ := crosses
  have supported : connectorSupport G P (connectorCell P x) (connectorCell P y) :=
    ⟨x,y,rfl,rfl,he,fun z => hn (hx.symm.trans (z.1.trans hy))⟩
  obtain ⟨e,c,h₁,h₂⟩ := physical_connector_type_of_support G P supported
  have ha' : physicalConnectorEnds G P e c = a := (congrArg Prod.fst h₁).trans hx
  have hb' : physicalConnectorEnds G P e (!c) = b := (congrArg Prod.fst h₂).trans hy
  exact ⟨e,c,by rwa [ha'],by rwa [hb']⟩

end
end DenseVTSpanning
