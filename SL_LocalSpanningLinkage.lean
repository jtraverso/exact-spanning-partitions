module

public import SL_LocalHamilton
public import SL_ContractedRectangle
public import SL_LinkageScale

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- Vertex-spanning linkage for arbitrary distinct ordered terminals. One
pair is distinguished and covers exactly the vertices outside the other
paths. The short-path index type can be empty. -/
theorem local_spanning_linkage_at_threshold {V I : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] (R : V → V → Prop) (endpt : I × Bool ↪ V)
    (s t : V) (hst : s ≠ t) (hs : ∀ z, endpt z ≠ s) (ht : ∀ z, endpt z ≠ t)
    (g β τ γ a : ℝ) (hb : 0 < β) (hbg : β ≤ g) (hgt : g ≤ τ)
    (htg : 4096*τ ≤ γ) (hga : γ ≤ a) (ha : a ≤ 1)
    (hrect : TwoSidedRectangle R Finset.univ Finset.univ g β τ)
    (hout : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (R v)).card:ℝ))
    (hin : ∀ v, γ*(Fintype.card V:ℝ) ≤ ((Finset.univ.filter (fun u => R u v)).card:ℝ))
    (hmax : ∀ v, ((Finset.univ.filter (R v)).card:ℝ) ≤ a*Fintype.card V)
    (hcount : (Fintype.card I:ℝ) ≤ g^2*Fintype.card V/128)
    (hscale : 256*1000000000*(a/β + Real.log (2/(γ*β*g))) ≤ γ^2*g^3*Fintype.card V) :
    let h := 4*hamiltonLadderIndex g
    ∃ (p : I → Fin (h+2) ↪ V) (u : List V),
      (∀ i, p i ⟨0,by omega⟩ = endpt (i,false) ∧ p i ⟨h+1,by omega⟩ = endpt (i,true) ∧
        ∀ x y : Fin (h+2), x.val+1=y.val → R (p i x) (p i y)) ∧
      (∀ i j, i ≠ j → Disjoint (Finset.univ.image (p i)) (Finset.univ.image (p j))) ∧
      (s :: (u ++ [t])).IsChain R ∧ (s :: (u ++ [t])).Nodup ∧
      ∀ v, v ∈ s :: (u ++ [t]) ↔ ¬ ∃ i x, p i x = v := by
  classical
  letI : Nonempty V := ⟨s⟩
  let m := Fintype.card V
  let h := 4*hamiltonLadderIndex g
  have hm : 0 < m := Fintype.card_pos
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hg := hb.trans_le hbg
  have hτ := hg.trans_le hgt
  have hgγ : g ≤ γ := by linarith only [hgt,htg,hτ]
  have hγ := hg.trans_le hgγ
  have hγ1 := hga.trans ha
  have hg1 := hgγ.trans hγ1
  have hb1 := hbg.trans hg1
  change 256*1000000000*(a/β + Real.log (2/(γ*β*g))) ≤ γ^2*g^3*m at hscale
  have hscale' : 1000000000*(a/β + Real.log (2/(γ*β*g))) ≤ γ^2*g^3*m := by
    by_cases hz : 0 ≤ a/β + Real.log (2/(γ*β*g))
    · linarith only [hscale,hz]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hz)).trans (by positivity)
  have B := hamilton_scale_at_threshold m g β τ γ a hm hb hbg hgt (by linarith) hga ha hscale'
  have gm : 128 ≤ g*(m:ℝ) := B.residualScale.trans (by
    have hb₂ : β*(m:ℝ) ≤ m := by simpa using mul_le_mul_of_nonneg_right hb1 hm0
    exact mul_le_mul_of_nonneg_left hb₂ hg.le)
  have mass : 2 ≤ β*(m:ℝ) := by
    have h' := mul_le_mul_of_nonneg_right hg1 (show 0 ≤ β*(m:ℝ) by positivity)
    linarith only [B.residualScale,h']
  obtain ⟨cost,loss⟩ := linkage_short_path_budget m (Fintype.card I) g hg hg1 gm hcount
  change ((2+2*Fintype.card I+Fintype.card I*(h+2):ℕ):ℝ) ≤ g*m/2 at cost
  change ((Fintype.card I*(h+2)+1:ℕ):ℝ) ≤ g*m/4 at loss
  have deg : 2*τ*(m:ℝ) ≤ γ*m := mul_le_mul_of_nonneg_right (by linarith) hm0
  apply local_linkage_via_one_residual_pair R endpt s t hst hs ht g β τ h hm hb hg hgt
    (by linarith) (by simpa [Fintype.card_prod,Nat.mul_comm (Fintype.card I) 2] using cost) hrect
    (fun i => deg.trans (hout _)) (fun v => deg.trans (hin v)) B.routeLength B.routeRoom
  intro A hcard hs' ht'
  let s' : ↥A := ⟨s,hs'⟩
  let t' : ↥A := ⟨t,ht'⟩
  let W := EndpointQuotient t'
  let n := Fintype.card W
  let D := onePairIncomingRel (fun u v : ↥A => R u.val v.val) s' t'
  letI : Nonempty W := ⟨⟨s',fun he => hst (congrArg Subtype.val he)⟩⟩
  have order : n+1=A.card := endpoint_quotient_order A t'
  have nle : n ≤ m := by
    have hA : A.card ≤ m := Finset.card_le_univ A
    omega
  have bound : m ≤ n + (Fintype.card I*(h+2)+1) := by
    change m ≤ A.card+Fintype.card I*(h+2) at hcard
    omega
  have bound' := (Nat.cast_le (α := ℝ)).mpr bound
  rw [Nat.cast_add] at bound'
  have keep : (1-g/4)*(m:ℝ) ≤ n := by nlinarith only [bound',loss]
  have half : (m:ℝ)/2 ≤ n := by nlinarith only [keep,mul_le_mul_of_nonneg_right hg1 hm0,hm0]
  have sub := endpoint_quotient_geometry R A s' t' g β τ γ a hg.le hg1 hb.le hτ.le
    (by linarith only [htg,hγ1]) keep mass hrect hout hin hmax
  obtain ⟨rect,lo,li,hi⟩ := sub
  have lower : γ/2*(n:ℝ) ≤ γ*m-((m:ℝ)-n+1) := by
    nlinarith only [keep,gm,mul_le_mul_of_nonneg_right hgγ hm0,
      mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr nle) hγ.le]
  have upper (i : W) : ((Finset.univ.filter (D i)).card:ℝ) ≤ min (2*a) 1*n := by
    rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg n)]
    apply le_min
    · exact (hi i).trans (by nlinarith only [mul_le_mul_of_nonneg_left half (hγ.le.trans hga)])
    · simpa [n,W] using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (Finset.univ.filter (D i)))
  obtain ⟨start,C,hC⟩ := local_hamilton_at_threshold D (g/2) (β/2) (2*τ) (γ/2) (min (2*a) 1)
    (by positivity) (by linarith) (by linarith) (by linarith)
    (le_min (by linarith) (by linarith)) (min_le_right _ _) rect
    (fun i => lower.trans (lo i)) (fun j => lower.trans (li j)) upper
    (linkage_hamilton_threshold m n g β γ a hg hg1 hb hb1 hγ hγ1 (hγ.le.trans hga) half hscale)
  exact ⟨C,start,hC⟩

end
end DenseVTSpanning
