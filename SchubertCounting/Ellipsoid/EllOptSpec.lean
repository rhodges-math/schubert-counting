module

public import SchubertCounting.Ellipsoid.EllOpt

/-!
# Separation answers for polyhedra with nonempty interior

For a polyhedron `P = {x | C x ≤ b}` with nonempty interior, every dyadic point `y/2^p` has a
strong separation answer: either `y/2^p ∈ P`, or a nonzero integer vector `a` with
`a · x ≤ a · y/2^p` for all `x ∈ P`, here a violated row of `C`.

## Main results

* `Ellipsoid.EllData.exists_sepAnswer`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming Matrix

namespace EllData

variable {E : EllData}

/-- A separation answer exists at every point of `ℝ^d` for a polyhedron with nonempty
interior. -/
theorem exists_sepAnswer {d m : ℕ} {C : Fin m → Fin d → ℤ} {b : Fin m → ℤ}
    (hint : (interior (polyhedron C b)).Nonempty) (p : ℕ) (y : Fin d → ℤ) :
    ∃ a : Bool × (Fin d → ℤ), (a.1 = true ↔ dyV p y ∈ polyhedron C b) ∧ (a.1 = false →
      a.2 ≠ 0 ∧ ∀ x ∈ polyhedron C b, cvec a.2 ⬝ᵥ x ≤ cvec a.2 ⬝ᵥ dyV p y) := by
  by_cases hy : dyV p y ∈ polyhedron C b
  · exact ⟨(true, 0), by simp [hy]⟩
  · have hy' : ¬ ∀ i, row C i ⬝ᵥ dyV p y ≤ b i := hy
    obtain ⟨i, hi⟩ := not_forall.mp hy'
    replace hi := not_le.mp hi
    refine ⟨(false, C i), by simp [hy], fun _ => ⟨fun h0 => ?_, fun x hx => ?_⟩⟩
    · obtain ⟨x0, hx0⟩ := hint
      have h1 := interior_subset hx0 i
      have hr : row C i = 0 := by funext j; simp [row, show C i = 0 from h0]
      rw [hr, zero_dotProduct] at h1 hi
      have : (b i : ℝ) < 0 := hi
      linarith
    · exact (hx i).trans hi.le

end EllData

end Ellipsoid
