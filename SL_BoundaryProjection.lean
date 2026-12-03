module

public import SL_PhysicalSheetCuts
public import SL_RectangleRestriction

@[expose] public section
namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

/-- Independent embeddings of the two sides preserve the boundary of each
cut, including when the two domain subsets overlap. -/
theorem bipartiteBoundary_map {U V X Y : Type*} [DecidableEq U] [DecidableEq V]
    [DecidableEq X] [DecidableEq Y] (R : X → Y → Prop) [DecidableRel R]
    (e : U ↪ X) (f : V ↪ Y) (A L : Finset U) (B T : Finset V) :
    bipartiteBoundary R (A.map e) (B.map f) (L.map e) (T.map f) =
      bipartiteBoundary (fun u v => R (e u) (f v)) A B L T := by
  classical
  let w (z : X × Y) : ℕ := if R z.1 z.2 ∧
      ((z.1 ∈ L.map e ∧ z.2 ∉ T.map f) ∨ (z.1 ∉ L.map e ∧ z.2 ∈ T.map f)) then 1 else 0
  let v (z : U × V) : ℕ := if R (e z.1) (f z.2) ∧
      ((z.1 ∈ L ∧ z.2 ∉ T) ∨ (z.1 ∉ L ∧ z.2 ∈ T)) then 1 else 0
  unfold bipartiteBoundary
  simp only [Finset.card_filter]
  change (∑ z ∈ (A.map e).product (B.map f), w z) = ∑ z ∈ A.product B, v z
  calc
    _ = ∑ i ∈ A.map e, ∑ j ∈ B.map f, w (i,j) := Finset.sum_product (A.map e) (B.map f) w
    _ = ∑ i ∈ A, ∑ j ∈ B, v (i,j) := by simp only [Finset.sum_map,w,v,Finset.mem_map']
    _ = _ := (Finset.sum_product A B v).symm


/-- The vertex embedding into one sheet of the canonical double cover. -/
def sheetEmbedding {n : ℕ} (b : Bool) : V n ↪ V n × Bool where
  toFun v := (v,b)
  inj' _ _ h := congrArg Prod.fst h

theorem sheet_mapped_cut {n k d : ℕ} {P : Partition n} {G : SimpleGraph (V n)}
    (hcut : StrongCoverCuts G P d) (hkd : k ≤ d) (x : V n × Bool)
    (A B : Finset (V n))
    (hA : A.map (sheetEmbedding false) = blockSheet P x false)
    (hB : B.map (sheetEmbedding true) = blockSheet P x true)
    (L : Finset (V n)) (hL : L ⊆ A) (T : Finset (V n)) (hT : T ⊆ B) :
      ((d:ℝ)/80) * ((min k (min (L.card + T.card) ((A \ L).card + (B \ T).card)) : ℕ) : ℝ) ≤
        (bipartiteBoundary G.Adj A B L T : ℝ) := by
  classical
  let e := (sheetEmbedding false : V n ↪ _)
  let f := (sheetEmbedding true : V n ↪ _)
  have hc := block_sheet_boundary hcut hkd x (L.map e) (hA ▸ Finset.map_subset_map.mpr hL)
    (T.map f) (hB ▸ Finset.map_subset_map.mpr hT)
  dsimp only at hc
  rw [← hA,← hB] at hc
  have sd (u : V n ↪ (V n × Bool)) (C D : Finset (V n)) (hs : D ⊆ C) :
      ((C.map u) \ (D.map u)).card = (C \ D).card := by
    have a := Finset.card_sdiff_add_card_eq_card (Finset.map_subset_map.mpr hs : D.map u ⊆ C.map u)
    have b := Finset.card_sdiff_add_card_eq_card hs
    simp only [Finset.card_map] at a
    omega
  change _ ≤ (bipartiteBoundary (LiftAdj G) (A.map e) (B.map f) (L.map e) (T.map f) : ℝ) at hc
  rw [bipartiteBoundary_map] at hc
  have er : (fun u v => LiftAdj G (e u) (f v)) = G.Adj := by
    funext u v
    apply propext
    exact ⟨And.right, fun h => ⟨(show false ≠ true by decide),h⟩⟩
  simpa only [er,e,f,sd (sheetEmbedding false) A L hL,sd (sheetEmbedding true) B T hT,Finset.card_map] using hc

end
end DenseVTSpanning
