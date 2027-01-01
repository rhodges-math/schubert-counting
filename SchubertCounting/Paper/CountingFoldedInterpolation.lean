module

public import SchubertCounting.SkewFields.RightRank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Star.Pi
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! # Central rectangular interpolation

One input stretch and one private stretch determine a polynomial. Evaluating it on
the output stretch is a rectangular matrix over the central field.
-/

@[expose] public section

namespace Counting

open Matrix

variable {k E : Type*} [Field k] [DivisionRing E] [Algebra k E]
variable {b h n : ℕ}

/-- The evaluation matrix for coefficient vectors of length `n`. -/
def foldedEvalMat {ι : Type*} (x : ι → k) (n : ℕ) : Matrix ι (Fin n) k :=
  rectVandermonde x 1 n

/-- The square evaluation matrix is Vandermonde. -/
theorem foldedEvalMat_eq_vandermonde (x : Fin n → k) :
    foldedEvalMat x n = vandermonde x :=
  (vandermonde_eq_projVandermonde x).symm

/-- Evaluate a bounded coefficient vector at a central scalar. -/
def foldedEval (x : k) (c : Fin n → E) : E :=
  ∑ j, algebraMap k E (x ^ j.val) * c j

/-- Matrix multiplication evaluates each polynomial at the corresponding node. -/
theorem foldedEvalMat_mulVec {ι : Type*} (x : ι → k) (c : Fin n → E) (i : ι) :
    ((foldedEvalMat x n).map (algebraMap k E) *ᵥ c) i = foldedEval (x i) c := by
  simp [foldedEvalMat, foldedEval, rectVandermonde_apply, Matrix.mulVec, dotProduct]

/-- The `(b + h) × b` matrix that extends a vector of length `b` by `h` zeros. -/
def foldedPad : Matrix (Fin (b + h)) (Fin b) k :=
  Matrix.of fun i j => if i = Fin.castAdd h j then 1 else 0

private theorem foldedPad_mulVec (v : Fin b → E) :
    (foldedPad (h := h) (k := k)).map (algebraMap k E) *ᵥ v =
      Fin.append v (fun _ : Fin h => 0) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [foldedPad, Matrix.mulVec, dotProduct]
  · have hne (j' : Fin b) : Fin.natAdd b j ≠ Fin.castAdd h j' := by
      intro he
      have hv := congrArg Fin.val he
      have hb := j'.isLt
      change b + j.val = j'.val at hv
      omega
    simp [foldedPad, Matrix.mulVec, dotProduct, hne]

/-- Coefficients of the interpolant with prescribed input and zero private values. -/
noncomputable def foldedCoeffs (x : Fin b → k) (y : Fin h → k) (v : Fin b → E) :
    Fin (b + h) → E :=
  ((vandermonde (Fin.append x y))⁻¹).map (algebraMap k E) *ᵥ
    Fin.append v (fun _ : Fin h => 0)

/-- Evaluating the interpolant on the concatenated nodes recovers the prescribed values. -/
theorem foldedCoeffs_sample (x : Fin b → k) (y : Fin h → k)
    (hx : Function.Injective (Fin.append x y)) (v : Fin b → E) :
    (fun i => foldedEval (Fin.append x y i) (foldedCoeffs x y v)) =
      Fin.append v (fun _ : Fin h => 0) := by
  let A : Matrix (Fin (b + h)) (Fin (b + h)) k := vandermonde (Fin.append x y)
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  have he : A.map (algebraMap k E) * A⁻¹.map (algebraMap k E) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hrun :
      A.map (algebraMap k E) *ᵥ foldedCoeffs x y v = Fin.append v (fun _ : Fin h => 0) := by
    rw [foldedCoeffs, Matrix.mulVec_mulVec, he, Matrix.one_mulVec]
  funext i
  rw [← foldedEvalMat_mulVec (Fin.append x y), foldedEvalMat_eq_vandermonde]
  exact congrFun hrun i

/-- The input restriction recovers the prescribed values. -/
theorem foldedCoeffs_on_input (x : Fin b → k) (y : Fin h → k)
    (hx : Function.Injective (Fin.append x y)) (v : Fin b → E) (j : Fin b) :
    foldedEval (x j) (foldedCoeffs x y v) = v j := by
  simpa only [Fin.append_left] using congrFun (foldedCoeffs_sample x y hx v) (Fin.castAdd h j)

/-- The interpolant vanishes at every private node. -/
theorem foldedCoeffs_on_private (x : Fin b → k) (y : Fin h → k)
    (hx : Function.Injective (Fin.append x y)) (v : Fin b → E) (j : Fin h) :
    foldedEval (y j) (foldedCoeffs x y v) = 0 := by
  simpa only [Fin.append_right] using congrFun (foldedCoeffs_sample x y hx v) (Fin.natAdd b j)

/-- The rectangular substitution from input values to values on the output stretch. -/
noncomputable def foldedRect (x : Fin b → k) (y z : Fin h → k) : Matrix (Fin h) (Fin b) k :=
  foldedEvalMat z (b + h) * (vandermonde (Fin.append x y))⁻¹ * foldedPad

/-- The same central rectangular matrix evaluates interpolants with division-ring coefficients. -/
theorem foldedRect_mulVec (x : Fin b → k) (y z : Fin h → k) (v : Fin b → E) :
    (foldedRect x y z).map (algebraMap k E) *ᵥ v =
      fun i => foldedEval (z i) (foldedCoeffs x y v) := by
  rw [foldedRect, Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, foldedPad_mulVec, ← foldedCoeffs]
  funext i
  exact foldedEvalMat_mulVec z _ i

end Counting
