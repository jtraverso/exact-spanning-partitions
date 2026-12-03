module

public import SL_PhysicalBlockScale
public import SL_PhysicalSheets

@[expose] public section
namespace DenseVTSpanning

open scoped Classical
noncomputable section

/-- The two projections of a lifted class cover its full coarse fibre. In
the paired case they are disjoint; in the ordinary case both equal the fibre. -/
theorem physical_sheet_orders {n k : ℕ} {G : SimpleGraph (V n)} {α : ℝ}
    (P : Partition n) (hG : Host α G) (hP : Admissible α G P)
    (hk : 0 < k) (hdeg : ∀ u, CoreDegree G P u = k) (x : V n × Bool) :
    (if P.paired then 2 else 1) * P.r * (physicalSheet P x true).card = n := by
  let F := Finset.univ.filter (fun u => P.block u = P.block x.1)
  have hcard : P.r*F.card = n := physical_block_order P hG hP (P.block x.1)
  cases hp : P.paired with
  | false =>
    have hf : physicalSheet P x true = F := by
      ext u
      constructor
      · intro hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1.symm⟩
      · intro hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.symm,
          fun ht => Bool.noConfusion (hp.symm.trans ht)⟩
    simpa [hp,hf] using hcard
  | true =>
    have hc : physicalSheet P x false ∪ physicalSheet P x true = F := by
      ext u
      constructor
      · intro hu
        rcases Finset.mem_union.mp hu with hl|hr
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.1.symm⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.1.symm⟩
      · intro hu
        have hbit : ∃ b : Bool, x.2 = P.side x.1 ↔ b = P.side u := by
          cases x.2 <;> cases P.side x.1 <;> cases P.side u <;> decide
        obtain ⟨b,hb⟩ := hbit
        have hmem : u ∈ physicalSheet P x b := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.symm,fun _ => hb⟩
        cases b with
        | false => exact Finset.mem_union_left _ hmem
        | true => exact Finset.mem_union_right _ hmem
    have hd : Disjoint (physicalSheet P x false) (physicalSheet P x true) := by
      apply Finset.disjoint_left.mpr
      intro u hfalse htrue
      have hl := (Finset.mem_filter.mp hfalse).2.2 hp
      have hr := (Finset.mem_filter.mp htrue).2.2 hp
      have hiff : false = P.side u ↔ true = P.side u := hl.symm.trans hr
      cases hu : P.side u with
      | false => exact Bool.noConfusion ((hiff.mp hu.symm).trans hu)
      | true => exact Bool.noConfusion ((hiff.mpr hu.symm).trans hu)
    have hs := physical_sheet_card_eq P hk hdeg x
    have hsum := Finset.card_union_of_disjoint hd
    rw [hc,hs] at hsum
    rw [hsum,Nat.mul_add] at hcard
    have horder : 2*(P.r*(physicalSheet P x true).card) = n := by omega
    simpa [hp,Nat.mul_assoc] using horder

/-- The projected side order lies between n/(2r) and n/r, uniformly over the
two types of blocks. These are multiplication inequalities over naturals. -/
theorem physical_sheet_size_bounds {n k : ℕ} {G : SimpleGraph (V n)} {α : ℝ}
    (P : Partition n) (hG : Host α G) (hP : Admissible α G P)
    (hk : 0 < k) (hdeg : ∀ u, CoreDegree G P u = k) (x : V n × Bool) :
    P.r*(physicalSheet P x true).card ≤ n ∧ n ≤ 2*(P.r*(physicalSheet P x true).card) := by
  have h := physical_sheet_orders P hG hP hk hdeg x
  cases hp : P.paired <;> simp [hp,Nat.mul_assoc] at h <;> omega

end
end DenseVTSpanning
