module

public import SL_DisjointShortRoutes

@[expose] public section

namespace DenseVTSpanning

open scoped Classical BigOperators
noncomputable section

def ladderSpineStep {V : Type*} (R : V → V → Prop) (n : ℕ) : V → V → Prop :=
  if n%2 = 0 then R else fun x y => R y x

/-- Positions of the two odd spine ends joined by the j-th directed path. -/
def ladderOddPort {k : ℕ} (j : Fin k) (side : Bool) : Fin (4*k+2) :=
  if side then ⟨4*k-2*j.val,by omega⟩ else ⟨2*j.val+1,by omega⟩

private theorem oddPort_injective (k : ℕ) :
    Function.Injective (fun z : Fin k × Bool => ladderOddPort z.1 z.2) := by
  rintro ⟨i,si⟩ ⟨j,sj⟩ he
  have h := congrArg Fin.val he
  cases si <;> cases sj <;> simp [ladderOddPort] at h ⊢ <;> omega

def routeVertices {J V : Type*} [Fintype J] [DecidableEq V] {n : ℕ}
    (p : J → Fin n ↪ V) : Finset V :=
  Finset.univ.biUnion fun i => Finset.univ.image (p i)

private theorem vertex_in_routes {J V : Type*} [Fintype J] [DecidableEq V] {n : ℕ}
    (p : J → Fin n ↪ V) (i : J) (j : Fin n) : p i j ∈ routeVertices p :=
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩

private theorem routeVertices_card {J V : Type*} [Fintype J] [DecidableEq V] {n : ℕ}
    (p : J → Fin n ↪ V) : (routeVertices p).card ≤ Fintype.card J*n := by
  calc
    _ ≤ ∑ i : J, (Finset.univ.image (p i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : J, n := Finset.sum_le_sum (fun i _ => by
      simpa only [Finset.card_univ,Fintype.card_fin] using (Finset.card_image_le (f := (p i : Fin n → V))
        (s := Finset.univ)))
    _ = _ := by simp

private theorem separated_routes_injective {J V : Type*} [DecidableEq V] {n : ℕ}
    (p : J → Fin n ↪ V) (ends : J × Bool ↪ V) (T : Finset V)
    (hend : ∀ i j, p i j ∈ T → p i j = ends (i,false) ∨ p i j = ends (i,true))
    (hd : ∀ i l, i ≠ l → Disjoint ((Finset.univ.image (p i)) \ T)
      ((Finset.univ.image (p l)) \ T)) :
    Function.Injective (fun z : J × Fin n => p z.1 z.2) := by
  rintro ⟨i,a⟩ ⟨l,b⟩ he
  change p i a = p l b at he
  have hil : i = l := by
    by_contra hne
    by_cases ht : p i a ∈ T
    · have htl : p l b ∈ T := he ▸ ht
      have L : ∃ s : Bool, p i a = ends (i,s) := (hend i a ht).elim
        (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      have Q : ∃ s : Bool, p l b = ends (l,s) := (hend l b htl).elim
        (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      obtain ⟨s,hs⟩ := L
      obtain ⟨r,hr⟩ := Q
      exact hne (congrArg Prod.fst (ends.injective (hs.symm.trans (he.trans hr))))
    · apply Finset.disjoint_left.mp (hd i l hne)
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,ht⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨b,Finset.mem_univ _,he.symm⟩,ht⟩
  subst l
  exact Prod.ext rfl ((p i).injective he)

/-- Actual alternating spines and odd directed paths. Every interior of an
odd directed path avoids all spines and every initially protected vertex. -/
structure PhysicalLadderFamily {I V : Type*} [Fintype I] [DecidableEq V]
    (R : V → V → Prop) (A W T : Finset V) (ends : I × Bool ↪ V) (k h : ℕ) where
  spine : I → Fin (4*k+2) ↪ V
  path : I × Fin k → Fin (h+2) ↪ V
  spineStart : ∀ i, spine i 0 = ends (i,false)
  spineEnd : ∀ i, spine i ⟨4*k+1,by omega⟩ = ends (i,true)
  spineStep : ∀ i j l, j.val+1 = l.val → ladderSpineStep R j.val (spine i j) (spine i l)
  spineInside : ∀ i j, spine i j ∈ A \ W
  spineProtected : ∀ i j, spine i j ∈ T → spine i j = ends (i,false) ∨ spine i j = ends (i,true)
  spineInjective : Function.Injective (fun z : I × Fin (4*k+2) => spine z.1 z.2)
  pathStart : ∀ z, path z 0 = spine z.1 (ladderOddPort z.2 false)
  pathEnd : ∀ z, path z ⟨h+1,by omega⟩ = spine z.1 (ladderOddPort z.2 true)
  pathStep : ∀ z j l, j.val+1=l.val → R (path z j) (path z l)
  pathInside : ∀ z j, path z j ∈ A \ W
  pathInjective : Function.Injective (fun z : (I × Fin k) × Fin (h+2) => path z.1 z.2)
  pathInteriors : ∀ z j, 0 < j.val → j.val < h+1 → path z j ∉ T ∪ routeVertices spine

theorem physical_ladders_vertex_budget {I V : Type*} [Fintype I] [DecidableEq V]
    {R : V → V → Prop} {A W T : Finset V} {ends : I × Bool ↪ V} {k h : ℕ}
    (p : PhysicalLadderFamily R A W T ends k h) :
    (routeVertices p.spine ∪ routeVertices p.path).card ≤
      Fintype.card I*(4*k+2) + Fintype.card I*k*(h+2) := by
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (routeVertices_card p.spine)
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using routeVertices_card p.path))

/-- First route all alternating spines, then mark the entire union of their
vertices before simultaneously routing all odd directed paths. -/
theorem physical_ladders_of_rectangles {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (R : V → V → Prop) (A W T : Finset V) (ends : I × Bool ↪ V) (k h : ℕ) (g b τ : ℝ)
    (hm : 0 < A.card) (hb : 0 < b) (hg : 0 < g) (hgt : g ≤ τ) (hbt : b/2 ≤ τ)
    (hrect : TwoSidedRectangle R A A g b τ)
    (htrans : TwoSidedRectangle (fun x y => R y x) A A g b τ)
    (hout : ∀ v ∈ A, 2*τ*A.card ≤ ((A.filter (R v)).card : ℝ))
    (hin : ∀ v ∈ A, 2*τ*A.card ≤ ((A.filter (fun u => R u v)).card : ℝ))
    (hlenS : 2 < ((4*k:ℕ):ℝ)*g) (hqS : ((4*k:ℕ):ℝ)+2 < b*A.card/2)
    (hlenP : 2 < (h:ℝ)*g) (hqP : (h:ℝ)+2 < b*A.card/2)
    (hcost : ((W.card+T.card+Fintype.card I*(4*k+2)+Fintype.card I*k*(h+2):ℕ):ℝ) ≤ g*A.card/2)
    (hends : ∀ z, ends z ∈ A \ W ∧ ends z ∈ T) :
    Nonempty (PhysicalLadderFamily R A W T ends k h) := by
  classical
  let alt (j : ℕ) := ladderSpineStep R j
  have hrectS (j : ℕ) : TwoSidedRectangle (alt j) A A g b τ := by
    by_cases he : j%2=0
    · simpa only [alt,ladderSpineStep,if_pos he] using hrect
    · simpa only [alt,ladderSpineStep,if_neg he] using htrans
  have hcostS : ((W.card+T.card+Fintype.card I*(4*k+2):ℕ):ℝ) ≤ g*A.card/2 :=
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hcost
  obtain ⟨sp,hs,hsd⟩ := disjoint_short_routes (fun _ j => alt j) A W T
    (fun i => ends (i,false)) (fun i => ends (i,true)) g b τ (4*k)
    hm hb hg hgt hbt hcostS (fun _ => hrectS)
    (fun i => by
      simpa [alt,ladderSpineStep] using (hout _ (Finset.mem_sdiff.mp (hends (i,false)).1).1))
    (fun _ j v hv => by
      by_cases he : j%2=0
      · simpa only [alt,ladderSpineStep,if_pos he] using hin v hv
      · simpa only [alt,ladderSpineStep,if_neg he] using hout v hv)
    hlenS hqS (fun i => hends (i,false)) (fun i => hends (i,true))
    (fun i he => Bool.false_ne_true (congrArg Prod.snd (ends.injective he)))
  have hsi := separated_routes_injective sp ends T (fun i => (hs i).2.2.2.2) hsd
  let ports : (I × Fin k) × Bool ↪ V :=
    ⟨fun z => sp z.1.1 (ladderOddPort z.1.2 z.2), by
      rintro ⟨⟨i,j⟩,s⟩ ⟨⟨l,j'⟩,s'⟩ he
      have hz := @hsi (i,ladderOddPort j s) (l,ladderOddPort j' s') he
      have hil := congrArg Prod.fst hz
      have hjs := oddPort_injective k (a₁ := (j,s)) (a₂ := (j',s')) (congrArg Prod.snd hz)
      have hj : j = j' := congrArg (fun x : Fin k × Bool => x.1) hjs
      have hh : s = s' := congrArg (fun x : Fin k × Bool => x.2) hjs
      exact Prod.ext (Prod.ext hil hj) hh⟩
  let U := T ∪ routeVertices sp
  have hpEnd (z : (I × Fin k) × Bool) : ports z ∈ A \ W ∧ ports z ∈ U :=
    ⟨(hs z.1.1).1 _,Finset.mem_union_right _ (vertex_in_routes sp z.1.1 _)⟩
  have hu : U.card ≤ T.card + Fintype.card I*(4*k+2) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (routeVertices_card sp) _)
  have hcostP : ((W.card+U.card+Fintype.card (I × Fin k)*(h+2):ℕ):ℝ) ≤ g*A.card/2 := by
    apply le_trans _ hcost
    apply Nat.cast_le.mpr
    rw [Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨q,hq,hqd⟩ := disjoint_short_routes (fun _ _ => R) A W U
    (fun z => ports (z,false)) (fun z => ports (z,true)) g b τ h
    hm hb hg hgt hbt hcostP (fun _ _ => hrect)
    (fun z => hout _ (Finset.mem_sdiff.mp (hpEnd (z,false)).1).1)
    (fun _ _ => hin) hlenP hqP (fun z => hpEnd (z,false)) (fun z => hpEnd (z,true))
    (fun z he => Bool.false_ne_true (congrArg Prod.snd (ports.injective he)))
  refine ⟨⟨sp,q,(fun i => (hs i).2.1),(fun i => (hs i).2.2.1),
    (fun i => (hs i).2.2.2.1),(fun i => (hs i).1),(fun i => (hs i).2.2.2.2),
    hsi,(fun z => (hq z).2.1),(fun z => (hq z).2.2.1),
    (fun z => (hq z).2.2.2.1),(fun z => (hq z).1),
    separated_routes_injective q ports U (fun z => (hq z).2.2.2.2) hqd,?_⟩⟩
  intro z j hj hj' hU
  rcases (hq z).2.2.2.2 j hU with h₁ | h₂
  · have he := congrArg Fin.val ((q z).injective (h₁.trans (hq z).2.1.symm))
    change j.val = 0 at he
    omega
  · have he := congrArg Fin.val ((q z).injective (h₂.trans (hq z).2.2.1.symm))
    change j.val = h+1 at he
    omega

end
end DenseVTSpanning
