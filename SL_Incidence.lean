module

public import SL_F03Statements

@[expose] public section

/-! The signed-incidence step of the rooted-subdivision reduction.
Each edge is indexed by its increasing pair of vertices, as in the challenge.
Roots of degree zero take part in imbalance removal and carry incidence weight zero. -/

namespace DenseVTSpanning

open scoped BigOperators Classical

noncomputable section

private theorem sign_ne_eq_neg (b c : Bool) (hne : b ≠ c) :
    Sign c = - Sign b := by
  cases b <;> cases c <;> simp_all [Sign]

private theorem both_colours_flipped (a b x y : Bool) (ha : a ≠ x) (hb : b ≠ y) :
    (x ≠ y ↔ a ≠ b) := by
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all

private theorem edgePairs_sum_as_rows {h : ℕ} (H : SimpleGraph (V h))
    (w : V h × V h → ℤ) :
    (∑ e ∈ EdgePairs H, w e) =
      ∑ u : V h, ∑ v : V h, if u < v ∧ H.Adj u v then w (u,v) else 0 := by
  classical
  rw [EdgePairs, Finset.sum_filter]
  exact Finset.sum_product Finset.univ Finset.univ
    (fun e : V h × V h => if e.1 < e.2 ∧ H.Adj e.1 e.2 then w e else 0)

/-- Weighted undirected handshaking on the challenge's ordered edge representatives. -/
theorem edgePairs_sum_end_weights {h : ℕ} (H : SimpleGraph (V h)) (w : V h → ℤ) :
    (∑ e ∈ EdgePairs H, (w e.1 + w e.2)) =
      ∑ u : V h, (H.degree u : ℤ) * w u := by
  classical
  let A := fun (u v : V h) => if u < v ∧ H.Adj u v then w u else 0
  let B := fun (u v : V h) => if u < v ∧ H.Adj u v then w v else 0
  have hrow (u v : V h) :
      A u v + B v u = if H.Adj u v then w u else 0 := by
    by_cases hadj : H.Adj u v
    · have hrev : H.Adj v u := hadj.symm
      rcases lt_trichotomy u v with hlt | heq | hgt
      · simp [A, B, hlt, not_lt_of_ge hlt.le, hadj, hrev]
      · subst v
        exact (H.irrefl hadj).elim
      · simp [A, B, hgt, not_lt_of_ge hgt.le, hadj, hrev]
    · have hrev : ¬ H.Adj v u := fun hvu => hadj hvu.symm
      simp [A, B, hadj, hrev]
  calc
    (∑ e ∈ EdgePairs H, (w e.1 + w e.2)) =
        ∑ u : V h, ∑ v : V h, (A u v + B u v) := by
          rw [edgePairs_sum_as_rows]
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          by_cases he : u < v ∧ H.Adj u v <;> simp [A, B, he]
    _ = (∑ u : V h, ∑ v : V h, A u v) + (∑ u : V h, ∑ v : V h, B u v) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ u : V h, ∑ v : V h, A u v) + (∑ u : V h, ∑ v : V h, B v u) := by
          exact congrArg (fun z : ℤ => (∑ u : V h, ∑ v : V h, A u v) + z)
            Finset.sum_comm
    _ = ∑ u : V h, ∑ v : V h, (A u v + B v u) := by
          simp only [Finset.sum_add_distrib]
    _ = ∑ u : V h, ∑ v : V h, if H.Adj u v then w u else 0 := by
          simp_rw [hrow]
    _ = ∑ u : V h, (H.degree u : ℤ) * w u := by
          apply Finset.sum_congr rfl
          intro u _
          calc
            (∑ v : V h, if H.Adj u v then w u else 0) =
                ∑ _v ∈ H.neighborFinset u, w u := by
                  rw [H.neighborFinset_eq_filter, Finset.sum_filter]
            _ = (H.degree u : ℤ) * w u := by
                  simp [nsmul_eq_mul]

/-- Removing distinct surviving roots subtracts their entire signed mass. -/
theorem imbalance_remove_roots {n h : ℕ} (F : Finset (V n)) (s : V n → Bool)
    (root : V h → V n) (hinj : Function.Injective root)
    (hsurv : ∀ u, root u ∉ F) :
    Imbalance (F ∪ Finset.univ.image root) s =
      Imbalance F s - ∑ u : V h, Sign (s (root u)) := by
  classical
  let I : Finset (V n) := Finset.univ.image root
  have hsum : (∑ v : V n, if v ∈ I then Sign (s v) else 0) =
      ∑ u : V h, Sign (s (root u)) := by
    calc
      _ = ∑ v ∈ I, Sign (s v) := by rw [← Finset.sum_filter]; simp
      _ = ∑ u : V h, Sign (s (root u)) := by
        exact Finset.sum_image (fun _ _ _ _ hab => hinj hab)
  have hdiff : Imbalance F s - Imbalance (F ∪ I) s =
      ∑ v : V n, if v ∈ I then Sign (s v) else 0 := by
    rw [Imbalance, Imbalance, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hi : v ∈ I
    · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hi
      subst v
      simp [hi, hsurv]
    · by_cases hf : v ∈ F <;> simp [hi, hf]
  change Imbalance (F ∪ I) s = _
  omega

/-- In an actual bipartite host, the auxiliary signs are the negatives of the
corresponding root signs. Summing over increasing edges gives a degree weight. -/
theorem auxiliary_sign_sum {n h : ℕ} (G : SimpleGraph (V n)) (H : SimpleGraph (V h))
    (s : V n → Bool) (hcol : Colouring G s) (root : V h → V n)
    (left right : V h × V h → V n)
    (hl : ∀ e ∈ EdgePairs H, G.Adj (root e.1) (left e))
    (hr : ∀ e ∈ EdgePairs H, G.Adj (root e.2) (right e)) :
    (∑ e ∈ EdgePairs H, (Sign (s (left e)) + Sign (s (right e)))) =
      -(∑ u : V h, (H.degree u : ℤ) * Sign (s (root u))) := by
  classical
  rw [← edgePairs_sum_end_weights H (fun u => Sign (s (root u))), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [sign_ne_eq_neg _ _ (hcol _ _ (hl e he)), sign_ne_eq_neg _ _ (hcol _ _ (hr e he))]
  ring

/-- This is the equivalence between the E17 condition on all roots and the
E12d condition on the terminals of the interior paths, after root deletion. -/
theorem subdivision_terminal_balance_iff {n h : ℕ}
    (G : SimpleGraph (V n)) (H : SimpleGraph (V h)) (F : Finset (V n))
    (s : V n → Bool) (hcol : Colouring G s)
    (root : V h → V n) (hinj : Function.Injective root) (hsurv : ∀ u, root u ∉ F)
    (left right : V h × V h → V n)
    (hl : ∀ e ∈ EdgePairs H, G.Adj (root e.1) (left e))
    (hr : ∀ e ∈ EdgePairs H, G.Adj (root e.2) (right e)) :
    ((∑ e ∈ EdgePairs H, (Sign (s (left e)) + Sign (s (right e)))) =
      2 * Imbalance (F ∪ Finset.univ.image root) s) ↔
    ((∑ u : V h, ((H.degree u : ℤ) - 2) * Sign (s (root u))) = -2 * Imbalance F s) := by
  classical
  have hweights :
      (∑ u : V h, ((H.degree u : ℤ) - 2) * Sign (s (root u))) =
        (∑ u : V h, (H.degree u : ℤ) * Sign (s (root u))) -
          2 * ∑ u : V h, Sign (s (root u)) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [auxiliary_sign_sum G H s hcol root left right hl hr,
      imbalance_remove_roots F s root hinj hsurv, hweights]
  omega

/-- A replacement path of positive edge length has an interior request of
order length minus one. Its endpoint-colour rule follows from the root rule. -/
theorem subdivision_interior_order_parity {n : ℕ}
    (G : SimpleGraph (V n)) (s : V n → Bool) (hcol : Colouring G s)
    (u v x y : V n) (hx : G.Adj u x) (hy : G.Adj v y)
    (len : ℕ) (hpos : 0 < len) (hpar : len % 2 = 0 ↔ s u = s v) :
    (len - 1) % 2 = 0 ↔ s x ≠ s y := by
  have hmod : (len - 1) % 2 = 0 ↔ ¬ len % 2 = 0 := by omega
  rw [hmod, hpar, both_colours_flipped _ _ _ _ (hcol _ _ hx) (hcol _ _ hy)]

end

end DenseVTSpanning
