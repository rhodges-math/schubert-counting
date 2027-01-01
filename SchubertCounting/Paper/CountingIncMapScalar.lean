module

public import SchubertCounting.Paper.CountingIncMapMatrix

/-! # The scalar incidence matrix (2.19)

For `𝔄 = K` with the basis `ℬ = (1)`, the incidence matrix of Definition 2.15 has the scalar
entries (2.19), `Inc_{(i,j),(a,b)} = (L_F)_{ia} (L_G⁻¹)_{bj}`. For the Deodhar products
`L_F = X(x)` and `L_G = Y(y)` of §2.4 it is the matrix `paramMatrix a a' z q` at `q = (x, y)`,
which is also the incidence operator `Incidence.operator` of the commuting case.

* `scalarBasis K`: the basis `(1)` of `K`.
* `incMatrix_scalar`: **(2.19)**.
* `incMatrix_scalar_eq_spaceMap`: in the scalar case `Inc` is `spaceMap L_F L_G⁻¹`.
* `incMatrix_scalar_eq_paramMatrix`, `incMatrix_scalar_eq_operator`: for the Deodhar products,
  `Inc(q)` is `paramMatrix a a' z q` and `Incidence.operator a a' z x y`.
* `incA_scalar_eq_mulVec`: `Inc^K s = Inc s`.
-/

@[expose] public section

namespace Counting.IncMap

open Matrix Incidence BruhatIntervals.TypeA

noncomputable section

variable {n : ℕ} (K : Type*) [Field K]

/-- The basis `ℬ = (1)` of `K` over itself. -/
abbrev scalarBasis : Module.Basis Unit K K := Module.Basis.singleton Unit K

variable {K} {z : Equiv.Perm (Fin n)}

/-- **(2.19).** For `𝔄 = K` and `ℬ = (1)`, `Inc_{(i,j),(a,b)} = (L_F)_{ia} (L_G⁻¹)_{bj}`. -/
theorem incMatrix_scalar (LF LG : Matrix (Fin n) (Fin n) K) (e : LowerPos n) (f : AllowedPos z) :
    incMatrix (scalarBasis K) z LF LG (e, ()) (f, ()) =
      LF e.row f.1.row * LG⁻¹ f.1.col e.col := by
  rw [incMatrix_block, LinearMap.toMatrix_apply, Module.Basis.singleton_apply,
    Module.Basis.singleton_repr, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, one_mul, Matrix.nonsing_inv_eq_ringInverse]

/-- The scalar incidence matrix, with the basis index omitted. -/
def scalarInc (z : Equiv.Perm (Fin n)) (LF LG : Matrix (Fin n) (Fin n) K) :
    Matrix (LowerPos n) (AllowedPos z) K :=
  (incMatrix (scalarBasis K) z LF LG).submatrix (fun e => (e, ())) (fun f => (f, ()))

/-- In the scalar case the incidence matrix is `spaceMap L_F L_G⁻¹`, the matrix of
`S ↦ L_F S L_G⁻¹` in the coordinates of the allowed positions. -/
theorem incMatrix_scalar_eq_spaceMap (LF LG : Matrix (Fin n) (Fin n) K) :
    scalarInc z LF LG = spaceMap LF LG⁻¹ := by
  ext e f
  exact incMatrix_scalar LF LG e f

/-- The inverse of a Deodhar product is the product of the inverse factors. -/
theorem ringInverse_shearX (a : Equiv.Perm (Fin n)) (y : ℕ → K) :
    Ring.inverse (shearX a z y) = shearXInv a z y := by
  rw [show shearX a z y = ((⟨shearX a z y, shearXInv a z y, shearX_mul_shearXInv a z y,
    shearXInv_mul_shearX a z y⟩ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)
    from rfl, Ring.inverse_unit]
  rfl

/-- For the Deodhar products `L_F = X(x)` and `L_G = Y(y)` with `q = (x, y)`, the scalar
incidence matrix `Inc(q)` is `paramMatrix a a' z q`. -/
theorem incMatrix_scalar_eq_paramMatrix (a a' : Equiv.Perm (Fin n)) {d : ℕ} (q : Fin d → K) :
    scalarInc z (shearX a z (xPart (paramCount a z) q)) (shearX a' z (yPart (paramCount a z) q)) =
      paramMatrix a a' z q := by
  rw [incMatrix_scalar_eq_spaceMap, Matrix.nonsing_inv_eq_ringInverse, ringInverse_shearX]
  rfl

/-- For the Deodhar products, the scalar incidence matrix is the incidence operator of the
commuting case. -/
theorem incMatrix_scalar_eq_operator (a a' : Equiv.Perm (Fin n)) {d : ℕ} (q : Fin d → K) :
    scalarInc z (shearX a z (xPart (paramCount a z) q)) (shearX a' z (yPart (paramCount a z) q)) =
      operator a a' z (xPart (paramCount a z) q) (yPart (paramCount a z) q) := by
  rw [incMatrix_scalar_eq_paramMatrix, operator_eq_paramMatrix]

/-- In the scalar case `Inc^K s = Inc s`. -/
theorem incA_scalar_eq_mulVec (LF LG : Matrix (Fin n) (Fin n) K) (s : AllowedPos z → K) :
    incA K K z LF LG s = scalarInc z LF LG *ᵥ s := by
  funext e
  rw [incA_apply, incMatrix_scalar_eq_spaceMap, Matrix.nonsing_inv_eq_ringInverse]
  simp only [Matrix.mulVec, dotProduct, spaceMap]
  exact Finset.sum_congr rfl fun f _ => by ring

end

end Counting.IncMap
