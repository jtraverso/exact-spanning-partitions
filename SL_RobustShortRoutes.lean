module

public import SL_RobustRouteLayers

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Recover a simple route backwards. Previously chosen suffix vertices are
excluded at each predecessor selection. Edge i uses the specified relation R i. -/
theorem robust_layer_route (R : ℕ → V → V → Prop) (D : Finset V) (s : V) (q : ℝ)
    (hs : s ∈ D) (h : ℕ) (hq : (h:ℝ)+2 < q) (v : V)
    (hv : v ∈ robustRouteLayer R D s q h) (hsv : s ≠ v) :
    ∃ p : Fin (h+2) ↪ V,
      (∀ i, p i ∈ D) ∧
      p ⟨0,by omega⟩ = s ∧ p ⟨h+1,by omega⟩ = v ∧
      ∀ i j : Fin (h+2), i.val+1=j.val → R i.val (p i) (p j) := by
  let L := robustRouteLayer R D s q
  have recover (d : ℕ) (B : Finset V) (u : V) (hsize : B.card+d ≤ h)
      (hu : u ∈ L d) (hsu : s ≠ u) (hsB : s ∉ B) (huB : u ∉ B) :
      ∃ f : ℕ → V, f 0 = s ∧ f (d+1) = u ∧
        (∀ i ≤ d+1, f i ∈ D ∧ f i ∉ B) ∧
        (∀ i ≤ d+1, ∀ j ≤ d+1, f i = f j → i=j) ∧
        ∀ i < d+1, R i (f i) (f (i+1)) := by
    induction d generalizing B u with
    | zero =>
      have hu' : u ∈ D ∧ R 0 s u := Finset.mem_filter.mp hu
      let f (i : ℕ) := if i=0 then s else u
      refine ⟨f,by simp [f],by simp [f],?_,?_,?_⟩
      · intro i hi
        by_cases h0 : i=0
        · simpa [f,h0] using And.intro hs hsB
        · simpa [f,h0] using And.intro hu'.1 huB
      · intro i hi j hj hij
        by_cases h0 : i=0 <;> by_cases h1 : j=0
        · omega
        · simp [f,h0,h1,hsu] at hij
        · simp [f,h0,h1,Ne.symm hsu] at hij
        · omega
      · intro i hi
        have h0 : i=0 := by omega
        simpa [h0,f] using hu'.2
    | succ d ih =>
      let N := (L d).filter (fun w => R (d+1) w u)
      have hu' : u ∈ D ∧ q ≤ (N.card:ℝ) := Finset.mem_filter.mp hu
      let denied := insert s (insert u B)
      have hcap : denied.card ≤ h+2 := by
        have h₁ := Finset.card_insert_le s (insert u B)
        have h₂ := Finset.card_insert_le u B
        dsimp only [denied]
        omega
      have hcapR : (denied.card : ℝ) ≤ (h:ℝ)+2 := by exact_mod_cast hcap
      have hnot : ¬ N ⊆ denied := by
        intro hh
        have hle : (N.card : ℝ) ≤ denied.card := Nat.cast_le.mpr (Finset.card_le_card hh)
        linarith only [hle,hcapR,hq,hu'.2]
      have hchoose : ∃ w ∈ N, w ∉ denied := by
        by_contra! hbad
        exact hnot hbad
      obtain ⟨w,hw,hfree⟩ := hchoose
      have hclean : w ≠ s ∧ w ≠ u ∧ w ∉ B := by simpa [denied] using hfree
      have hwt := Finset.mem_filter.mp hw
      have hcap' : (insert u B).card+d ≤ h := by
        have := Finset.card_insert_le u B
        omega
      obtain ⟨f,hstart,hend,hD,hinj,hstep⟩ := ih (insert u B) w hcap' hwt.1 hclean.1.symm
        (by simp [hsu,hsB]) (by simp [hclean.2.1,hclean.2.2])
      let f' (i : ℕ) := if i=d+2 then u else f i
      refine ⟨f',by simpa [f'] using hstart,by simp [f'],?_,?_,?_⟩
      · intro i hi
        by_cases he : i=d+2
        · simpa [f',he] using And.intro hu'.1 huB
        · have hold := hD i (by omega)
          exact ⟨by simpa [f',he] using hold.1,by
            simpa [f',he] using (fun hB => hold.2 (Finset.mem_insert_of_mem hB) : f i ∉ B)⟩
      · intro i hi j hj hij
        by_cases hi' : i=d+2 <;> by_cases hj' : j=d+2
        · omega
        · have hfj : f j ≠ u := fun e => (hD j (by omega)).2 (Finset.mem_insert.mpr (Or.inl e))
          simp [f',hi',hj',Ne.symm hfj] at hij
        · have hfi : f i ≠ u := fun e => (hD i (by omega)).2 (Finset.mem_insert.mpr (Or.inl e))
          simp [f',hi',hj',hfi] at hij
        · exact hinj i (by omega) j (by omega) (by simpa [f',hi',hj'] using hij)
      · intro i hi
        have h₀ : i ≠ d+2 := by omega
        by_cases he : i=d+1
        · subst i
          simpa [f',hend] using hwt.2
        · have h₁ : i+1 ≠ d+2 := by omega
          simpa [f',h₀,h₁,he] using hstep i (by omega)
  obtain ⟨f,f0,fv,hD,hinj,hstep⟩ := recover h ∅ v (by simp) hv hsv (by simp) (by simp)
  let p : Fin (h+2) ↪ V := ⟨fun i => f i.val,fun i j hij => Fin.ext (hinj i.val
    (by have := i.isLt; omega) j.val (by have := j.isLt; omega) hij)⟩
  refine ⟨p,fun i => (hD i.val (by have := i.isLt; omega)).1,f0,fv,?_⟩
  intro i j hij
  change R i.val (f i.val) (f j.val)
  rw [← hij]
  exact hstep _ (by have := j.isLt; omega)

/-- A prescribed sequence of h+1 arc orientations has a simple path between
any two distinct live ends. The hypotheses are the local rectangles and
semidegrees, the deleted-vertex budget, and explicit length inequalities. -/
theorem simple_route_of_rectangles (R : ℕ → V → V → Prop) (A W : Finset V) (s v : V)
    (g b τ : ℝ) (h : ℕ) (hm : 0 < A.card) (hb : 0 < b) (hg : 0 < g) (hgt : g ≤ τ)
    (hbt : b/2 ≤ τ) (hW : (W.card : ℝ) ≤ g*A.card/2)
    (hr : ∀ j, TwoSidedRectangle (R j) A A g b τ)
    (hout : 2*τ*A.card ≤ ((A.filter (R 0 s)).card : ℝ))
    (hin : ∀ j, ∀ w ∈ A, 2*τ*A.card ≤ ((A.filter (fun u => R j u w)).card : ℝ))
    (hlen : 2 < (h:ℝ)*g) (hq : (h:ℝ)+2 < b*A.card/2)
    (hs : s ∈ A \ W) (hv : v ∈ A \ W) (hsv : s ≠ v) :
    ∃ p : Fin (h+2) ↪ V, (∀ i, p i ∈ A \ W) ∧
      p ⟨0,by omega⟩ = s ∧ p ⟨h+1,by omega⟩ = v ∧
      ∀ i j : Fin (h+2), i.val+1=j.val → R i.val (p i) (p j) := by
  have hfull := robust_route_layers_saturate R A W s g b τ h hm hb hg hgt hbt hW hr hout hin hlen
  exact robust_layer_route R (A \ W) s _ hs h hq v (by rwa [hfull]) hsv

end
end DenseVTSpanning
