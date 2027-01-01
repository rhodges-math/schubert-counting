module

public import SchubertCounting.Paper.CountingFoldedTupleShape
public import SchubertCounting.Paper.CountingFoldedRegularCode
public import SchubertCounting.Paper.CountingFoldedOrderCode
public import SchubertCounting.Paper.CountingFoldedHomogeneousCode
public import SchubertCounting.Paper.CountingFoldedDehomCode

/-! # The fixed tuple as an algorithm on a binary field table -/

@[expose] public section

namespace Counting.FoldedTupleShape

open Complexity FPFields FPLinearAlgebra LinearProgramming

noncomputable section

variable (R : FoldedTupleShape)

/-- The first passing stretch candidate in the working field. -/
def workingGammaCode (z : List Bool) : List Bool :=
  foldedOrderCode R.working.code z (R.stretchLimit z) (trialS 2 (R.working.dim z))

/-- Finding the stretch generator in the working field takes polynomial time. -/
theorem workingGammaCode_FP : R.workingGammaCode ∈ FP :=
  foldedOrderCode_FP R.working.code id_mem_FP R.stretchLimit_unary fun hZ hI =>
    trialS_FP (UnaryFn.const 2) (R.working.dim_unary.comp hZ) hI

/-- The stretch generator embedded into the wrap field. -/
def gammaCode (z : List Bool) : List Bool :=
  liftCoords 2 (R.working.dim z) (R.wrap.dim z) (R.workingGammaCode z)

/-- Computing the stretch generator takes polynomial time. -/
theorem gammaCode_FP : R.gammaCode ∈ FP :=
  liftCoords_FP (UnaryFn.const 2) R.working.dim_unary R.wrap.dim_unary R.workingGammaCode_FP

/-- The last-step generator of the conjugation field, embedded into the wrap field. -/
def alphaCode (z : List Bool) : List Bool :=
  unitS 2 (R.wrap.dim z) (R.preConjugate.dim z)

/-- Computing `α` takes polynomial time. -/
theorem alphaCode_FP : R.alphaCode ∈ FP :=
  unitS_FP (UnaryFn.const 2) R.wrap.dim_unary R.preConjugate.dim_unary

/-- The last-step generator of the wrap field. -/
def betaCode (z : List Bool) : List Bool :=
  unitS 2 (R.wrap.dim z) (R.preWrap.dim z)

/-- Computing `β` takes polynomial time. -/
theorem betaCode_FP : R.betaCode ∈ FP :=
  unitS_FP (UnaryFn.const 2) R.wrap.dim_unary R.preWrap.dim_unary

/-- The working-field Frobenius acting on the wrap-field codes. -/
def tauCode (z x : List Bool) : List Bool :=
  tfrob 2 (R.wrap.dim z) (R.wrap.table z) x (R.working.dim z)

/-- Computing `τ` takes polynomial time. -/
theorem tauCode_FP {Z X : List Bool → List Bool} (hZ : Z ∈ FP) (hX : X ∈ FP) :
    (fun q => R.tauCode (Z q) (X q)) ∈ FP :=
  tfrob_FP (UnaryFn.const 2) (R.wrap.dim_unary.comp hZ) (fun _ => by decide)
    (mem_FP_comp hZ R.wrap.table_FP) hX (R.working.dim_unary.comp hZ)

/-- The homogeneous tuple over the wrap field. -/
def homogeneousCode (z : List Bool) : List Bool :=
  foldedHomogeneousCode R.wrap.code z (R.gammaCode z) (R.alphaCode z) (R.betaCode z)
    (R.tauCode z) (R.inputs z) (R.cycle z) (R.letters z)

/-- Computing the homogeneous tuple takes polynomial time. -/
theorem homogeneousCode_FP : R.homogeneousCode ∈ FP :=
  foldedHomogeneousCode_FP R.wrap.code id_mem_FP R.gammaCode_FP R.alphaCode_FP R.betaCode_FP
    R.inputs_unary R.cycle_unary R.letters_unary (fun hZ hX => R.tauCode_FP hZ hX)

/-- The affine matrices over the wrap field. -/
def affineCode (z : List Bool) : List Bool :=
  foldedDehomCode R.wrap.code z (R.homogeneousCode z) (R.active z) (R.cycle z)

/-- Computing the affine tuple takes polynomial time. -/
theorem affineCode_FP : R.affineCode ∈ FP :=
  foldedDehomCode_FP R.wrap.code id_mem_FP R.homogeneousCode_FP R.active_unary R.cycle_unary

/-- The fixed affine tuple over the field of the input table. -/
def tupleCode (z : List Bool) : List Bool :=
  R.base.regularTuple R.wrap z (R.affineCode z) (R.active z) (R.cycle z) (R.totalDegree z)

/-- The complete fixed substitution is computed in polynomial bit time. -/
theorem tupleCode_FP : R.tupleCode ∈ FP :=
  R.base.regularTuple_FP R.wrap id_mem_FP R.affineCode_FP R.active_unary R.cycle_unary
    R.totalDegree_unary

end
end Counting.FoldedTupleShape
