module

public import SL_OrbitAvoid

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- The ordinary label forgets the side. In a paired block the side is part
of the label and may be swapped coherently by a host automorphism. -/
def connectorCell {n : ℕ} (P : Partition n) (v : V n) : Fin P.r × Bool :=
  (P.block v, P.paired && P.side v)

def connectorCellCount {n : ℕ} (P : Partition n) := if P.paired then 2*P.r else P.r

theorem connectorCell_invariant {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)} {P : Partition n}
    (hP : Admissible α G P) {e : Equiv.Perm (V n)} (he : IsAut G e) (u v : V n) :
    connectorCell P (e u) = connectorCell P (e v) ↔ connectorCell P u = connectorCell P v := by
  have h := hP.2.2.2.1 e he u v
  cases hp : P.paired with
  | false => simpa [connectorCell,hp] using h.1
  | true =>
    simp only [connectorCell,hp,Bool.true_and, Prod.mk.injEq]
    exact ⟨fun ⟨hb,hs⟩ => ⟨h.1.mp hb,(h.2 hp (h.1.mp hb)).mp hs⟩,
      fun ⟨hb,hs⟩ => ⟨h.1.mpr hb,(h.2 hp hb).mpr hs⟩⟩

theorem connectorCell_internal {n : ℕ} (P : Partition n) {x y u v : V n}
    (hx : connectorCell P x = connectorCell P u) (hy : connectorCell P y = connectorCell P v) :
    Internal P x y ↔ Internal P u v := by
  have xb : P.block x = P.block u := congrArg Prod.fst hx
  have yb : P.block y = P.block v := congrArg Prod.fst hy
  cases hp : P.paired with
  | false => simp [Internal,hp,xb,yb]
  | true =>
    have xs : P.side x = P.side u := by simpa [connectorCell,hp] using congrArg Prod.snd hx
    have ys : P.side y = P.side v := by simpa [connectorCell,hp] using congrArg Prod.snd hy
    simp [Internal,hp,xb,yb,xs,ys]

/-- On the host partition an available ordered cell pair has a representative
outside W, for Q=r on ordinary blocks and Q=2r on paired blocks. -/
theorem admissible_connector_avoids {n : ℕ} {α : ℝ} {G : SimpleGraph (V n)} {P : Partition n}
    (hG : Host α G) (hP : Admissible α G P) (u v : V n) (hadj : G.Adj u v)
    (W : Finset (V n)) (hsmall : 2*(connectorCellCount P)^2*W.card < n) :
    ∃ x y, G.Adj x y ∧ connectorCell P x = connectorCell P u ∧
      connectorCell P y = connectorCell P v ∧ x ∉ W ∧ y ∉ W := by
  cases hp : P.paired with
  | false =>
    obtain ⟨x,y,he,hx,hy,hxW,hyW⟩ := physical_connector_avoids G P.block hG.2.1
      (fun g hg a b => (hP.2.2.2.1 g hg a b).1) u v hadj W
      (by simpa [connectorCellCount,hp] using hsmall)
    exact ⟨x,y,he,by simpa [connectorCell,hp] using hx,by simpa [connectorCell,hp] using hy,hxW,hyW⟩
  | true =>
    let enc := Fintype.equivFin (Fin P.r × Bool)
    obtain ⟨x,y,he,hx,hy,hxW,hyW⟩ := physical_connector_avoids G
      (fun z => enc (connectorCell P z)) hG.2.1
      (fun g hg a b => by simpa only [enc.injective.eq_iff] using connectorCell_invariant hP hg a b)
      u v hadj W (by simpa [connectorCellCount,hp,Nat.mul_comm] using hsmall)
    exact ⟨x,y,he,enc.injective hx,enc.injective hy,hxW,hyW⟩

/-- One endpoint per unordered noninternal faulty edge suffices to block
all of them. The count is exactly the budget used in the frozen statement. -/
def connectorFaultEdges {n : ℕ} (P : Partition n) (J : SimpleGraph (V n)) :=
  (EdgePairs J).filter (fun z => ¬ Internal P z.1 z.2)

def connectorFaultCover {n : ℕ} (P : Partition n) (J : SimpleGraph (V n)) :=
  (connectorFaultEdges P J).image Prod.fst

theorem connectorFaultCover_card {n : ℕ} (P : Partition n) (J : SimpleGraph (V n)) :
    (connectorFaultCover P J).card ≤ (connectorFaultEdges P J).card := Finset.card_image_le

theorem connectorFaultCover_blocks {n : ℕ} (P : Partition n) (J : SimpleGraph (V n)) {x y : V n}
    (hxy : ¬ Internal P x y) (hx : x ∉ connectorFaultCover P J)
    (hy : y ∉ connectorFaultCover P J) : ¬ J.Adj x y := by
  intro he
  rcases lt_or_gt_of_ne he.ne with h|h
  · apply hx
    apply Finset.mem_image.mpr
    exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,he⟩,hxy⟩,rfl⟩
  · have hyx : ¬ Internal P y x := fun q => hxy ⟨q.1.symm,fun hp => Ne.symm (q.2 hp)⟩
    apply hy
    apply Finset.mem_image.mpr
    exact ⟨(y,x),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,he.symm⟩,hyx⟩,rfl⟩

end
end DenseVTSpanning
