module

public import SchubertCounting.Paper.CountingFoldedFieldTable
public import SchubertCounting.Paper.CountingFoldedSizesCode

/-! # Field sequence for the binary fixed tuple -/

@[expose] public section

namespace Counting

open Complexity FPLinearAlgebra LinearProgramming

/-- Input format for a fixed substitution over a binary table field. -/
structure FoldedTupleShape where
  /-- The original field and its coordinate table. -/
  base : FoldedFieldTable
  /-- Bound on the square pencil size. -/
  sizeBound : List Bool → ℕ
  /-- Number of active letters. -/
  active : List Bool → ℕ
  /-- The bound is polynomial-time in unary. -/
  sizeBound_unary : UnaryFn sizeBound
  /-- The number of active letters is polynomial-time in unary. -/
  active_unary : UnaryFn active

namespace FoldedTupleShape

variable (R : FoldedTupleShape)

/-- The active letters plus the homogenizing letter. -/
abbrev letters (z : List Bool) : ℕ := R.active z + 1

/-- The number of letters is polynomial-time in unary. -/
theorem letters_unary : UnaryFn R.letters := R.active_unary.add (UnaryFn.const 1)

/-- Side length for each matrix before restricting scalars. -/
abbrev cycle (z : List Bool) : ℕ := foldedCycle (R.sizeBound z) (R.letters z)

/-- The cycle length is polynomial-time in unary. -/
theorem cycle_unary : UnaryFn R.cycle :=
  foldedCycle_unary R.sizeBound_unary R.letters_unary

/-- Number of prescribed input coordinates. -/
abbrev inputs (z : List Bool) : ℕ := foldedInputCount (R.sizeBound z) (R.letters z)

/-- The number of inputs is polynomial-time in unary. -/
theorem inputs_unary : UnaryFn R.inputs :=
  foldedInputCount_unary R.sizeBound_unary R.letters_unary

/-- Number of stretches times their combined endpoint bound. -/
abbrev stretchLimit (z : List Bool) : ℕ := foldedStretchLimit (R.sizeBound z) (R.letters z)

/-- The stretch limit is polynomial-time in unary. -/
theorem stretchLimit_unary : UnaryFn R.stretchLimit :=
  foldedStretchLimit_unary R.sizeBound_unary R.letters_unary

/-- The degree of the wrap orbit over the working field. -/
abbrev orbit (z : List Bool) : ℕ := foldedOrbitCount (R.sizeBound z) (R.letters z)

/-- The orbit length is polynomial-time in unary. -/
theorem orbit_unary : UnaryFn R.orbit :=
  foldedOrbitCount_unary R.sizeBound_unary R.letters_unary

/-- The degree of the working field over the original field. -/
abbrev workingDegree (z : List Bool) : ℕ :=
  foldedBinaryWorkingDegree (R.base.dim z) (R.sizeBound z) (R.letters z)

/-- The degree of the working field is polynomial-time in unary. -/
theorem workingDegree_unary : UnaryFn R.workingDegree :=
  foldedBinaryWorkingDegree_unary R.base.dim_unary R.sizeBound_unary R.letters_unary

/-- The computed working field, large enough to search for the stretch generator. -/
noncomputable def working : FoldedFieldTable :=
  R.base.tower R.workingDegree R.workingDegree_unary

/-- The number of quadratic steps preceding the last conjugation step. -/
abbrev preConjugateExponent (z : List Bool) : ℕ :=
  foldedCycleExponent (R.sizeBound z) (R.letters z) - 1

/-- The degree of the penultimate conjugation field over the working field. -/
abbrev preConjugateDegree (z : List Bool) : ℕ := 2 ^ R.preConjugateExponent z

/-- The degree of the penultimate conjugation field is polynomial-time in unary. -/
theorem preConjugateDegree_unary : UnaryFn R.preConjugateDegree := by
  have he := (foldedCycleExponent_unary R.sizeBound_unary R.letters_unary).sub (UnaryFn.const 1)
  exact ((UnaryFn.const 2).powMin he R.cycle_unary).of_eq fun _ =>
    min_eq_left (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

/-- The field just before the quadratic conjugation step. -/
noncomputable def preConjugate : FoldedFieldTable :=
  R.working.tower R.preConjugateDegree R.preConjugateDegree_unary

/-- The final quadratic step for the conjugation field. -/
noncomputable def conjugate : FoldedFieldTable :=
  R.preConjugate.tower (fun _ => 2) (UnaryFn.const 2)

/-- The quadratic steps after conjugation and before the final wrap step. -/
abbrev preWrapExponent (z : List Bool) : ℕ :=
  foldedOrbitExponent (R.sizeBound z) (R.letters z) -
    foldedCycleExponent (R.sizeBound z) (R.letters z) - 1

/-- The degree of the penultimate wrap field over the conjugation field. -/
abbrev preWrapDegree (z : List Bool) : ℕ := 2 ^ R.preWrapExponent z

/-- The degree of the penultimate wrapping field is polynomial-time in unary. -/
theorem preWrapDegree_unary : UnaryFn R.preWrapDegree := by
  have he := ((foldedOrbitExponent_unary R.sizeBound_unary R.letters_unary).sub
    (foldedCycleExponent_unary R.sizeBound_unary R.letters_unary)).sub (UnaryFn.const 1)
  exact ((UnaryFn.const 2).powMin he R.orbit_unary).of_eq fun _ =>
    min_eq_left (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))

/-- The field just before the last wrap step. -/
noncomputable def preWrap : FoldedFieldTable :=
  R.conjugate.tower R.preWrapDegree R.preWrapDegree_unary

/-- The field of the affine substitution before restricting scalars. -/
noncomputable def wrap : FoldedFieldTable :=
  R.preWrap.tower (fun _ => 2) (UnaryFn.const 2)

/-- The total relative degree used in restriction of scalars. -/
abbrev totalDegree (z : List Bool) : ℕ := R.orbit z * R.workingDegree z

/-- The total degree of the tower is polynomial-time in unary. -/
theorem totalDegree_unary : UnaryFn R.totalDegree :=
  R.orbit_unary.mul R.workingDegree_unary

/-- Side length of the output matrix tuple over the original field. -/
abbrev tupleSize (z : List Bool) : ℕ := R.cycle z * R.totalDegree z

/-- The size of the tuple is polynomial-time in unary. -/
theorem tupleSize_unary : UnaryFn R.tupleSize :=
  R.cycle_unary.mul R.totalDegree_unary

/-- The conjugation exponent plus one is the cycle exponent. -/
theorem preConjugateExponent_succ {z : List Bool} (hs : 0 < R.sizeBound z) :
    R.preConjugateExponent z + 1 = foldedCycleExponent (R.sizeBound z) (R.letters z) := by
  exact Nat.sub_add_cancel (foldedCycleExponent_pos hs (Nat.succ_pos (R.active z)))

/-- The conjugation and wrapping exponents together give the orbit exponent. -/
theorem preWrapExponent_add {z : List Bool} (hs : 0 < R.sizeBound z) :
    R.preConjugateExponent z + 1 + R.preWrapExponent z + 1 =
      foldedOrbitExponent (R.sizeBound z) (R.letters z) := by
  rw [R.preConjugateExponent_succ hs]
  have hh := foldedOrbitExponent_lt (l := R.letters z) hs
  dsimp only [preWrapExponent]
  omega

end FoldedTupleShape
end Counting
