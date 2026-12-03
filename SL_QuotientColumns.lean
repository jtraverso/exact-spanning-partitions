module

public import SL_F03Statements

@[expose] public section
namespace DenseVTSpanning

open scoped BigOperators Classical
noncomputable section

variable {B E : Type*} [Fintype B] [Fintype E] [DecidableEq B]

def quotientSignedColumn (ends : E → Bool → B) (sign : E → Bool → ℤ) (e : E) (j : B) : ℤ :=
  (if j = ends e false then sign e false else 0) + (if j = ends e true then sign e true else 0)

/-- The size of a signed edge column counts its two physical ends, allowing
loops and allowing cancellation when the ends lie in one block. -/
theorem quotient_column_norm (ends : E → Bool → B) (sign : E → Bool → ℤ)
    (hs : ∀ e b, |sign e b| = 1) (e : E) :
    (∑ j, |quotientSignedColumn ends sign e j|) ≤ 2 := by
  calc
    _ ≤ ∑ j, (|if j = ends e false then sign e false else 0| +
        |if j = ends e true then sign e true else 0|) := Finset.sum_le_sum fun j _ => abs_add_le _ _
    _ = 2 := by simp [Finset.sum_add_distrib,apply_ite abs,hs]

theorem quotient_gauged_column_sum (ends : E → Bool → B) (sign : E → Bool → ℤ)
    (σ : B → ℤ) (e : E) :
    (∑ j, σ j * quotientSignedColumn ends sign e j) =
      σ (ends e false)*sign e false + σ (ends e true)*sign e true := by
  simp [quotientSignedColumn,mul_add,Finset.sum_add_distrib,mul_ite]

end
end DenseVTSpanning
