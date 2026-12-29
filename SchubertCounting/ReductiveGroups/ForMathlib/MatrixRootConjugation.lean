import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Matrix-unit conjugation determines column support

The intertwining equation obtained after cancelling the inverse reads off a column directly.
This also covers coordinate sets of cardinality zero or one.
-/

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- A unit sending each off-diagonal matrix-unit line to its permuted line has the corresponding
permuted diagonal column support. -/
theorem column_support_of_root_conj (g : GeneralLinearGroup ι K) (σ : Equiv.Perm ι)
    (hroots : ∀ a b : ι, a ≠ b → ∃ c : K,
      (g : Matrix ι ι K) * single a b 1 * (↑(g⁻¹) : Matrix ι ι K) =
        c • single (σ a) (σ b) 1) (a i : ι) (hi : i ≠ σ a) :
    (g : Matrix ι ι K) i a = 0 := by
  let b := σ.symm i
  have hab : a ≠ b := by
    intro h
    apply hi
    rw [h]
    exact (σ.apply_symm_apply i).symm
  obtain ⟨c, hc⟩ := hroots a b hab
  have hm := congrArg (fun M : Matrix ι ι K => M * (g : Matrix ι ι K)) hc
  have hinv : (↑(g⁻¹) : Matrix ι ι K) * (g : Matrix ι ι K) = 1 := g.inv_val
  rw [Matrix.mul_assoc, hinv, Matrix.mul_one, smul_mul] at hm
  have he := congrArg (fun M : Matrix ι ι K => M i b) hm
  simpa only [mul_single_apply_same, mul_one, smul_apply, smul_eq_mul,
    single_mul_apply_of_ne 1 (σ a) (σ b) i b hi (g : Matrix ι ι K), mul_zero] using he

end Matrix
