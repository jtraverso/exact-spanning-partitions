module

public import SL_F03Statements

@[expose] public section

namespace DenseVTSpanning

open scoped BigOperators Classical

noncomputable section

private def connectorAutGroup {n : ℕ} (G : SimpleGraph (V n)) :
    Subgroup (Equiv.Perm (V n)) where
  carrier := {g | IsAut G g}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb x y => (ha _ _).trans (hb x y)
  inv_mem' := by
    intro g hg x y
    simpa using (hg (g.symm x) (g.symm y)).symm

/-- In a finite transitive action, the number of translates sending a fixed
point into a set is proportional to that set's cardinality. -/
private theorem connector_action_count {n : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    [MulAction Γ (V n)] (ht : ∀ x y : V n, ∃ g : Γ, g • x = y)
    (x : V n) (S : Finset (V n)) :
    n * (∑ g : Γ, if g • x ∈ S then 1 else 0) = S.card * Fintype.card Γ := by
  classical
  let c := ∑ g : Γ, if g • x = x then (1 : ℕ) else 0
  have same (y : V n) : (∑ g : Γ, if g • x = y then (1 : ℕ) else 0) = c := by
    obtain ⟨a, ha⟩ := ht x y
    let shift : Γ ≃ Γ :=
      ⟨fun g => a * g, fun g => a⁻¹ * g, fun g => by simp, fun g => by simp⟩
    rw [← shift.sum_comp (fun g : Γ => if g • x = y then (1 : ℕ) else 0)]
    apply Finset.sum_congr rfl
    intro g _
    have hiff : a • (g • x) = y ↔ g • x = x := by
      rw [← ha]
      exact (MulAction.injective a).eq_iff
    change (if (a * g) • x = y then 1 else 0) = _
    simp only [mul_smul, hiff]
  have count (T : Finset (V n)) :
      (∑ g : Γ, if g • x ∈ T then (1 : ℕ) else 0) = T.card * c := by
    calc
      _ = ∑ g : Γ, ∑ y ∈ T, if g • x = y then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        simp
      _ = ∑ y ∈ T, ∑ g : Γ, if g • x = y then (1 : ℕ) else 0 := Finset.sum_comm
      _ = T.card * c := by simp [same]
  have hall : Fintype.card Γ = n * c := by simpa [V] using count Finset.univ
  rw [count, hall]
  ring

private theorem connector_translate_avoids {n : ℕ} {Γ : Type*} [Group Γ] [Fintype Γ]
    [MulAction Γ (V n)] (ht : ∀ x y : V n, ∃ g : Γ, g • x = y)
    (u v : V n) (S : Finset (V n)) (hs : 2 * S.card < n) :
    ∃ g : Γ, g • u ∉ S ∧ g • v ∉ S := by
  classical
  by_contra hn
  have cover (g : Γ) :
      1 ≤ (if g • u ∈ S then 1 else 0) + (if g • v ∈ S then 1 else 0) := by
    by_cases hu : g • u ∈ S
    · simp only [if_pos hu]
      omega
    · have hv : g • v ∈ S := by
        by_contra hv
        exact hn ⟨g, hu, hv⟩
      simp [hu, hv]
  have hcount : Fintype.card Γ ≤
      (∑ g : Γ, if g • u ∈ S then 1 else 0) + (∑ g : Γ, if g • v ∈ S then 1 else 0) := by
    calc
      _ = ∑ _g : Γ, (1 : ℕ) := by simp
      _ ≤ ∑ g : Γ, ((if g • u ∈ S then 1 else 0) + (if g • v ∈ S then 1 else 0)) :=
        Finset.sum_le_sum fun g _ => cover g
      _ = _ := Finset.sum_add_distrib
  have hmass := Nat.mul_le_mul_left n hcount
  rw [Nat.mul_add, connector_action_count ht u S, connector_action_count ht v S] at hmass
  have hpos : 0 < Fintype.card Γ := Fintype.card_pos
  have hlt := Nat.mul_lt_mul_of_pos_right hs hpos
  rw [Nat.mul_assoc] at hlt
  omega

/-- Any ordered pair of cells supporting an edge still supports an actual
edge avoiding a set of fewer than n/(2Q²) vertices. The graph action need
only preserve equality of cell labels. -/
theorem physical_connector_avoids {n Q : ℕ} (G : SimpleGraph (V n))
    (label : V n → Fin Q)
    (ht : ∀ x y : V n, ∃ g : Equiv.Perm (V n), IsAut G g ∧ g x = y)
    (hinv : ∀ g : Equiv.Perm (V n), IsAut G g → ∀ x y,
      label (g x) = label (g y) ↔ label x = label y)
    (u v : V n) (hadj : G.Adj u v) (W : Finset (V n)) (hsmall : 2 * Q^2 * W.card < n) :
    ∃ x y : V n, G.Adj x y ∧ label x = label u ∧ label y = label v ∧ x ∉ W ∧ y ∉ W := by
  classical
  let A := connectorAutGroup G
  have hact (x y : V n) : ∃ g : A, g • x = y := by
    obtain ⟨g, hg, hxy⟩ := ht x y
    exact ⟨⟨g, hg⟩, hxy⟩
  let typ (g : A) : Fin Q × Fin Q := (label (g.val u), label (g.val v))
  let rep (p : Fin Q × Fin Q) : A :=
    if hp : ∃ k : A, typ k = p then Classical.choose hp else 1
  have rep_spec (g : A) : typ (rep (typ g)) = typ g := by
    have h : ∃ k : A, typ k = typ g := ⟨g, rfl⟩
    simpa only [rep, dif_pos h] using Classical.choose_spec h
  let S : Finset (V n) := Finset.univ.biUnion (fun p => W.image (rep p).val)
  have hcard : S.card ≤ Q^2 * W.card := by
    calc
      _ ≤ ∑ p : Fin Q × Fin Q, (W.image (rep p).val).card := Finset.card_biUnion_le
      _ = ∑ _p : Fin Q × Fin Q, W.card := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.card_image_of_injective _ (rep p).val.injective
      _ = _ := by simp [pow_two]
  have hbound : 2 * S.card < n :=
    (Nat.mul_le_mul_left 2 hcard).trans_lt (by simpa only [Nat.mul_assoc] using hsmall)
  obtain ⟨g, hgu, hgv⟩ := connector_translate_avoids hact u v S hbound
  let k := rep (typ g)
  have hku : label (k.val u) = label (g.val u) := congrArg Prod.fst (rep_spec g)
  have hkv : label (k.val v) = label (g.val v) := congrArg Prod.snd (rep_spec g)
  have hk : IsAut G k.val := k.property
  have hg : IsAut G g.val := g.property
  have avoid (z : V n) (hz : g • z ∉ S) : k.val.symm (g.val z) ∉ W := by
    intro hw
    apply hz
    apply Finset.mem_biUnion.mpr
    refine ⟨typ g, Finset.mem_univ _, Finset.mem_image.mpr ⟨_, hw, ?_⟩⟩
    exact k.val.apply_symm_apply _
  refine ⟨k.val.symm (g.val u), k.val.symm (g.val v), (hk _ _).1 ?_,
    (hinv k.val hk _ _).1 ?_, (hinv k.val hk _ _).1 ?_, avoid u hgu, avoid v hgv⟩
  · simpa only [k.val.apply_symm_apply] using (hg u v).2 hadj
  · simpa only [k.val.apply_symm_apply] using hku.symm
  · simpa only [k.val.apply_symm_apply] using hkv.symm

end

end DenseVTSpanning
