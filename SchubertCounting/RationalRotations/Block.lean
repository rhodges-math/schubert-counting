module

public import SchubertCounting.RationalRotations.Radial
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Compiler.IR.CompilerM
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Unitary disk rotations

The two-dimensional rotation block is expressed using the squared complex norm.
Its denominator is positive for every complex parameter.

## Main definitions

* `rotationBlock` is the two-dimensional unitary rotation.
* `polarRotation` evaluates this rotation in radius and angular coordinates.

## Main results

* `rotationBlock_mem_unitaryGroup` states that the block is unitary.
-/

@[expose] public section

noncomputable section

namespace RationalRotations

/-- The real denominator of a disk rotation. -/
def rotationDenom (z : ℂ) : ℝ := 1 + Complex.normSq z

/-- The denominator of a disk rotation is positive. -/
theorem rotationDenom_pos (z : ℂ) : 0 < rotationDenom z := by
  unfold rotationDenom
  linarith [Complex.normSq_nonneg z]

/-- The unitary rotation with disk parameter `z`. -/
def rotationBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 - Complex.normSq z) / rotationDenom z : ℝ),
      -(2 * star z) / (rotationDenom z : ℂ);
    (2 * z) / (rotationDenom z : ℂ),
      ((1 - Complex.normSq z) / rotationDenom z : ℝ)]

/-- The block at the zero parameter is the identity. -/
theorem rotationBlock_zero : rotationBlock 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotationBlock, rotationDenom]

/-- Every disk rotation is unitary. -/
theorem rotationBlock_mem_unitaryGroup (z : ℂ) :
    rotationBlock z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hdenom : rotationDenom z ≠ 0 := ne_of_gt (rotationDenom_pos z)
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [rotationBlock, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
        rotationDenom, Complex.normSq_apply] <;>
      field_simp [hdenom, rotationDenom] <;> ring

/-- The affine parameter of the open Bruhat cell represented by a disk rotation. -/
def bruhatParameter (z : ℂ) : ℂ := (1 - (Complex.normSq z : ℂ)) / (2 * z)

/-- A disk rotation with radius `r` and angular coordinate `θ`, of period one. -/
def polarRotation (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotationBlock ((r : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I))

/-- Polar rotation entries use the rational radial factors and the angular exponential. -/
theorem polarRotation_eq (r θ : ℝ) :
    polarRotation r θ =
      !![((radialA r : ℝ) : ℂ),
          -((radialU r : ℝ) : ℂ) * star (Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I));
        ((radialU r : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I),
          ((radialA r : ℝ) : ℂ)] := by
  let phase := Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)
  change rotationBlock ((r : ℂ) * phase) =
    !![((radialA r : ℝ) : ℂ), -((radialU r : ℝ) : ℂ) * star phase;
      ((radialU r : ℝ) : ℂ) * phase, ((radialA r : ℝ) : ℂ)]
  have hphase : Complex.normSq phase = 1 := by
    dsimp only [phase]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationBlock, rotationDenom, Complex.normSq_mul, Complex.normSq_ofReal,
      hphase, radialA, radialU, pow_two] <;> ring

end RationalRotations
