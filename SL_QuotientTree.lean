module

public import SL_QuotientColumns

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {B E : Type*} [Fintype B] [Fintype E] [DecidableEq B]

private def partialTransfers (ends : E → Bool → B) (sign : E → Bool → ℤ) (o : B)
    (S : Finset B) (σ : B → ℤ) (U : B → E → ℤ) : Prop :=
  (∀ b ∈ S, σ b = 1 ∨ σ b = -1) ∧ ∀ b ∈ S,
    (∀ e, |U b e| ≤ 1) ∧
    (∀ e z, ends e z ∉ S → U b e = 0) ∧
    ∀ j, (∑ e, U b e * quotientSignedColumn ends sign e j) =
      (if j=b then σ b else 0) - (if j=o then 1 else 0)

private theorem extendTransfers (ends : E → Bool → B) (sign : E → Bool → ℤ)
    (hs : ∀ e b, sign e b = 1 ∨ sign e b = -1) (o : B) (S : Finset B)
    (σ : B → ℤ) (U : B → E → ℤ) (H : partialTransfers ends sign o S σ U)
    (e : E) (d : Bool) (hp : ends e d ∈ S) (hq : ends e (!d) ∉ S) :
    ∃ σ' U', partialTransfers ends sign o (insert (ends e (!d)) S) σ' U' := by
  classical
  let p := ends e d
  let q := ends e (!d)
  change p ∈ S at hp
  change q ∉ S at hq
  change ∃ σ' U', partialTransfers ends sign o (insert q S) σ' U'
  have hne : p ≠ q := fun eq => hq (eq ▸ hp)
  let a := -σ p * sign e d
  let v := a * sign e (!d)
  have ha : a = 1 ∨ a = -1 := by
    rcases H.1 p hp with h|h <;> rcases hs e d with k|k <;> simp [a,h,k]
  have hv : v = 1 ∨ v = -1 := by
    rcases ha with h|h <;> rcases hs e (!d) with k|k <;> simp [v,h,k]
  have hap : a*sign e d = -σ p := by rcases hs e d with h|h <;> simp [a,h]
  have hcolumn (j : B) :
      a*quotientSignedColumn ends sign e j =
        (if j=q then v else 0) - (if j=p then σ p else 0) := by
    have ordered : quotientSignedColumn ends sign e j =
        (if j=p then sign e d else 0)+(if j=q then sign e (!d) else 0) := by
      cases d <;> simp [p,q,quotientSignedColumn,add_comm]
    rw [ordered,mul_add,mul_ite,mul_ite,hap]
    by_cases h₁ : j=p <;> by_cases h₂ : j=q <;> simp [h₁,h₂,hne,hne.symm,v] <;> ring
  let σ' j := if j=q then v else σ j
  let U' b e' := if b=q then U p e' + (if e'=e then a else 0) else U b e'
  have hzero : U p e = 0 := (H.2 p hp).2.1 e (!d) hq
  refine ⟨σ',U',?_,?_⟩
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · simpa [σ'] using hv
    · have hbq : b ≠ q := fun eq => hq (eq ▸ hb)
      simpa [σ',hbq] using H.1 b hb
  · intro b hb
    rcases Finset.mem_insert.mp hb with eq|hb
    · change b=q at eq
      subst b
      refine ⟨?_,?_,?_⟩
      · intro y
        by_cases hy : y=e
        · subst y
          rcases ha with h|h <;> simp [U',hzero,h]
        · simpa [U',hy] using (H.2 p hp).1 y
      · intro y z hz
        have hS : ends y z ∉ S := fun h => hz (Finset.mem_insert_of_mem h)
        have hy : y ≠ e := by
          rintro rfl
          by_cases h : z = d
          · subst z
            exact hS hp
          · have hh : z = !d := by cases z <;> cases d <;> simp_all
            rw [hh] at hz
            exact hz (Finset.mem_insert_self _ _)
        simp [U',hy,(H.2 p hp).2.1 y z hS]
      · intro j
        have hh := (H.2 p hp).2.2 j
        have eval : (∑ y, U' q y * quotientSignedColumn ends sign y j) =
            (∑ y, U p y * quotientSignedColumn ends sign y j) + a*quotientSignedColumn ends sign e j := by
          simp [U',add_mul,Finset.sum_add_distrib,ite_mul]
        rw [eval,hh,hcolumn]
        simp [σ'] <;> ring
    · have hbq : b ≠ q := fun eq => hq (eq ▸ hb)
      refine ⟨by simpa [U',hbq] using (H.2 b hb).1,?_,?_⟩
      · intro y z hz
        have hS : ends y z ∉ S := fun h => hz (Finset.mem_insert_of_mem h)
        simpa [U',hbq] using (H.2 b hb).2.1 y z hS
      · simpa [U',σ',hbq] using (H.2 b hb).2.2

/-- A connected signed quotient admits a gauge and bounded integral transfers
from one root to all its blocks. Each coefficient has absolute value at most
one, independently of the order of the quotient. A one-block quotient is included. -/
theorem connected_signed_unit_transfers (ends : E → Bool → B) (sign : E → Bool → ℤ)
    (hs : ∀ e b, sign e b = 1 ∨ sign e b = -1) (o : B)
    (hcross : ∀ S : Finset B, o ∈ S → S ≠ Finset.univ →
      ∃ e d, ends e d ∈ S ∧ ends e (!d) ∉ S) :
    ∃ (σ : B → ℤ) (U : B → E → ℤ), (∀ b, σ b = 1 ∨ σ b = -1) ∧
      (∀ b e, |U b e| ≤ 1) ∧ ∀ b j, (∑ e, U b e * quotientSignedColumn ends sign e j) =
        (if j=b then σ b else 0) - (if j=o then 1 else 0) := by
  classical
  suffices grow : ∀ m (S : Finset B), Fintype.card B-S.card = m → o ∈ S →
      (∃ σ U, partialTransfers ends sign o S σ U) →
      ∃ σ U, partialTransfers ends sign o Finset.univ σ U by
    have hstart : partialTransfers ends sign o {o} (fun _ => 1) (fun _ _ => 0) := by
      constructor
      · simp
      · intro b hb
        have he := Finset.mem_singleton.mp hb
        subst b
        simp
    obtain ⟨σ,U,h⟩ := grow _ {o} rfl (Finset.mem_singleton_self _) ⟨_,_,hstart⟩
    exact ⟨σ,U,fun b => h.1 b (Finset.mem_univ _),fun b => (h.2 b (Finset.mem_univ _)).1,
      fun b => (h.2 b (Finset.mem_univ _)).2.2⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hm ho data
    by_cases hall : S = Finset.univ
    · simpa only [hall] using data
    obtain ⟨e,d,hp,hq⟩ := hcross S ho hall
    obtain ⟨σ,U,H⟩ := data
    let q := ends e (!d)
    have hc : (insert q S).card = S.card+1 := Finset.card_insert_of_notMem hq
    have hsize := Finset.card_le_univ (insert q S)
    exact ih (Fintype.card B-(insert q S).card) (by omega) (insert q S) rfl
      (Finset.mem_insert_of_mem ho) (extendTransfers ends sign hs o S σ U H e d hp hq)

end
end DenseVTSpanning
