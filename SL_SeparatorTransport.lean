module

public import SL_OrbitBoundary
public import SL_OrbitComponents

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Push a separator bound from a finite subtype or enumeration onto its
physical vertices. Vertices of the deletion set outside the block only increase
the allowed charge. -/
theorem blockSeparatorBound_image {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (R : X → X → Prop) (B : Finset X) (e : Y → X) (hei : Function.Injective e)
    (he : ∀ x, x ∈ B ↔ ∃ y, e y = x) {k : ℝ}
    (hsep : BlockSeparatorBound (fun u v : Y => R (e u) (e v)) Finset.univ k) :
    BlockSeparatorBound R B k := by
  classical
  intro S T Z hpart hd hS hT hnone
  let pre (A : Finset X) := Finset.univ.filter (fun y : Y => e y ∈ A)
  have mem_pre (A : Finset X) (y : Y) : y ∈ pre A ↔ e y ∈ A := by simp [pre]
  have hp : pre S ∪ pre T = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro y
    have hyB : e y ∈ B := (he _).mpr ⟨y,rfl⟩
    have hy : e y ∈ S ∪ T := hpart.symm ▸ hyB
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hy).imp ((mem_pre S y).mpr) ((mem_pre T y).mpr))
  have hd' : Disjoint (pre S) (pre T) := Finset.disjoint_left.mpr (fun y hyS hyT =>
    Finset.disjoint_left.mp hd ((mem_pre S y).mp hyS) ((mem_pre T y).mp hyT))
  have nonempty_pre (W : Finset X) (hWB : W ⊆ B) (hW : (W \ Z).Nonempty) :
      (pre W \ pre Z).Nonempty := by
    obtain ⟨x,hx⟩ := hW
    obtain ⟨hxW,hxZ⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y,rfl⟩ := (he x).mp (hWB hxW)
    exact ⟨y,Finset.mem_sdiff.mpr ⟨(mem_pre W y).mpr hxW,fun h => hxZ ((mem_pre Z y).mp h)⟩⟩
  have hSB : S ⊆ B := fun _ hx => hpart ▸ Finset.mem_union_left T hx
  have hTB : T ⊆ B := fun _ hx => hpart ▸ Finset.mem_union_right S hx
  have mapped (W : Finset X) (y : Y) (h : y ∈ pre W \ pre Z) : e y ∈ W \ Z := by
    obtain ⟨hW,hZ⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨(mem_pre W y).mp hW,fun h => hZ ((mem_pre Z y).mpr h)⟩
  have hk := hsep (pre S) (pre T) (pre Z) hp hd' (nonempty_pre S hSB hS)
    (nonempty_pre T hTB hT) (fun u hu v hv => hnone _ (mapped S u hu) _ (mapped T v hv))
  have himg : (pre Z).image e ⊆ Z := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact (mem_pre Z y).mp hy
  have hcard : (pre Z).card ≤ Z.card := by
    rw [← Finset.card_image_of_injective (pre Z) hei]
    exact Finset.card_le_card himg
  have hc : ((pre Z).card : ℝ) ≤ Z.card := by exact_mod_cast hcard
  linarith only [hk,hc]

/-- Transport from the actual component graph of an orbit hull to the physical
set specified by its numeric label. -/
theorem orbit_block_separator_of_component {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) (U : Finset X) (x : X) {k : ℝ}
    (hsep : ∀ (C : (orbitSeedHull H U).ConnectedComponent) [Fintype C],
      BlockSeparatorBound C.toSimpleGraph.Adj Finset.univ k) :
    BlockSeparatorBound (orbitSeedHull H U).Adj
      (Finset.univ.filter (fun y => orbitSeedLabel H U x = orbitSeedLabel H U y)) k := by
  classical
  let K := orbitSeedHull H U
  let C := K.connectedComponentMk x
  letI : Fintype C := Fintype.ofFinite _
  apply blockSeparatorBound_image _ _ (fun y : C => y.val) Subtype.val_injective _ (hsep C)
  intro y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,orbitSeedLabel_eq_iff]
  constructor
  · intro h
    exact ⟨⟨y,(SimpleGraph.ConnectedComponent.eq.mpr h).symm⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    exact SimpleGraph.ConnectedComponent.eq.mp z.property.symm

end
end DenseVTSpanning
