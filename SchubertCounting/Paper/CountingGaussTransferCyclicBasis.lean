module

public import SchubertCounting.Paper.CountingRankRoundSpan
public import SchubertCounting.Paper.CountingGaussTransferBounds

/-!
# A split cyclic coordinate basis

For a fixed cyclic diagonal, the coordinate matrix has entries
`σ^q(b_l)`, multiplied by the wrap scalar on the wrapped positions.
The automorphism rows are independent. Permuting positions by cyclic
diagonal and applying the invertible coordinate matrices gives a linear
equivalence. A valuation trivial on the change of basis measures the same
least entry value in either coordinate family.
-/

@[expose] public section

namespace Counting

open Matrix

section Split

variable {F : Type*} [CommRing F] {m : ℕ}

/-- The wrap parameter multiplies entries that pass the last row of a cyclic diagonal. -/
def cyclicWrapFactor (z : Fˣ) (p q : Fin (m + 1)) : Fˣ :=
  if p < q then z else 1

/-- Read a row of cyclic coordinates after the constant basis change and wrap. -/
def cyclicCoordinateEval (G : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (z : Fˣ)
    (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  fun p q => (cyclicWrapFactor z p q : F) * (G *ᵥ x (p - q)) q

/-- The cyclic diagonal `d` of a matrix with the wrap undone: entry `q` is `x (d + q) q`
divided by its wrap factor. -/
def cyclicStrip (z : Fˣ) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (d : Fin (m + 1)) : Fin (m + 1) → F :=
  fun q => (↑((cyclicWrapFactor z (d + q) q)⁻¹) : F) * x (d + q) q

/-- Undo the wrap and apply the inverse coordinate matrix along each diagonal. -/
def cyclicCoordinateInverse (G : (Matrix (Fin (m + 1)) (Fin (m + 1)) F)ˣ) (z : Fˣ)
    (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  fun d l => ((↑G⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ cyclicStrip z x d) l

private theorem cyclicStrip_eval (G : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (z : Fˣ)
    (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (d : Fin (m + 1)) :
    cyclicStrip z (cyclicCoordinateEval G z x) d = G *ᵥ x d := by
  funext q
  rw [cyclicStrip, cyclicCoordinateEval, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]

/-- The coordinate inverse undoes the coordinate evaluation. -/
theorem cyclicCoordinateInverse_eval (G : (Matrix (Fin (m + 1)) (Fin (m + 1)) F)ˣ) (z : Fˣ)
    (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    cyclicCoordinateInverse G z (cyclicCoordinateEval ↑G z x) = x := by
  ext d l
  rw [cyclicCoordinateInverse, cyclicStrip_eval, Matrix.mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- The coordinate evaluation undoes the coordinate inverse. -/
theorem cyclicCoordinateEval_inverse (G : (Matrix (Fin (m + 1)) (Fin (m + 1)) F)ˣ) (z : Fˣ)
    (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    cyclicCoordinateEval ↑G z (cyclicCoordinateInverse G z x) = x := by
  ext p q
  change (cyclicWrapFactor z p q : F) *
      ((G : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ
          ((↑G⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ cyclicStrip z x (p - q))) q =
    x p q
  rw [Matrix.mulVec_mulVec, Units.mul_inv, one_mulVec, cyclicStrip, sub_add_cancel, ← mul_assoc,
    Units.mul_inv, one_mul]

/-- The split entries and cyclic basis coordinates are related by an
invertible linear change with constant coefficients. -/
def cyclicCoordinateEquiv (G : (Matrix (Fin (m + 1)) (Fin (m + 1)) F)ˣ) (z : Fˣ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F ≃ₗ[F] Matrix (Fin (m + 1)) (Fin (m + 1)) F where
  toFun := cyclicCoordinateEval G z
  invFun := cyclicCoordinateInverse G z
  left_inv := cyclicCoordinateInverse_eval G z
  right_inv := cyclicCoordinateEval_inverse G z
  map_add' x y := by
    ext p q
    change (cyclicWrapFactor z p q : F) *
        ((G : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ (x (p - q) + y (p - q))) q = _
    rw [mulVec_add, Pi.add_apply, mul_add]
    rfl
  map_smul' a x := by
    ext p q
    change (cyclicWrapFactor z p q : F) *
        ((G : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *ᵥ (a • x (p - q))) q =
      a * ((cyclicWrapFactor z p q : F) * ((G : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
        *ᵥ x (p - q)) q)
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring

end Split

section Valuation

variable {F : Type*} [Field F] {m : ℕ}
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

end Valuation

section Galois

variable {k K F : Type*} [Field k] [Field K] [Algebra k K] [Field F] [Algebra K F] {m : ℕ}

end Galois

end Counting
