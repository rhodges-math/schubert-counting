module

public import Mathlib.Tactic.NoncommRing
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Aesop.Constants
public import Aesop.Exception
public import Aesop.Forward.State.ApplyGoalDiff
public import Aesop.Forward.State.Initial
public import Aesop.Script.OptimizeSyntax
public import Aesop.Script.StructureDynamic
public import Aesop.Script.StructureStatic
public import Aesop.Script.UScriptToSScript
public import Aesop.Script.Util
public import Aesop.Search.Expansion.Basic
public import Aesop.Search.Expansion.Simp
public import Aesop.Search.Queue
public import Aesop.Tree.Free
public import Aesop.Tree.Stats
public import Aesop.Util.EqualUpToIds
public import Aesop.Util.Tactic
public import Aesop.Util.Tactic.Unfold
public import Aesop.Util.UnionFind
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import ImportGraph.Lean.Syntax
public import Init.Control.Option
public import Init.Control.Reader
public import Init.Control.State
public import Init.Control.StateRef
public import Init.Core
public import Lean.Data.Json.FromToJson.Extra
public import Lean.Elab.Attributes
public import Lean.Elab.ConfigEval.Commands
public import Lean.Elab.ConfigEval.DeriveEvalExpr
public import Lean.Elab.ConfigEval.DeriveEvalTerm
public import Lean.Elab.ConfigEval.MetaInstances
public import Lean.Elab.InfoTree.Types
public import Lean.Elab.Term
public import Lean.ExtraModUses
public import Lean.Meta.CollectMVars
public import Lean.Meta.CompletionName
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # A rank-one update over a division ring

Let `B (I - X) = I` and `Z (I - X (I + v u)) = I` over a division ring, with `u v = 0`, and put
`r = u B v ≠ 1`. Then `u Z v = r (1 - r)⁻¹` (`SkewFields.rankOne_update`). Row and column
vectors are matrices with one row or one column. The proof uses that a one-sided inverse of a
square matrix over a division ring is two-sided.
-/

@[expose] public section

namespace SkewFields

open Matrix

variable {D σ : Type*} [DivisionRing D] [Fintype σ] [DecidableEq σ]

/-- **Rank-one update**: `u Z v = r (1 - r)⁻¹` for `r = u B v`. -/
theorem rankOne_update {B Z X : Matrix σ σ D} {col : Matrix σ Unit D} {row : Matrix Unit σ D}
    (hB : B * (1 - X) = 1) (hZ : Z * (1 - X * (1 + col * row)) = 1) (hrc : row * col = 0)
    (hr : (row * B * col) () () ≠ 1) :
    (row * Z * col) () () = (row * B * col) () () * (1 - (row * B * col) () ())⁻¹ := by
  simp only [Matrix.mul_assoc] at hr ⊢
  have hB' : (1 - X) * B = 1 := mul_eq_one_comm.mp hB
  have hBX : B * X = B - 1 := by
    have := hB; rw [Matrix.mul_sub, Matrix.mul_one] at this; rw [← this]; abel
  have hZB : Z = B + Z * (X * (col * (row * B))) := by
    have e : Z * ((1 - X * (1 + col * row)) * B) = B := by
      rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
    have e' : (1 - X * (1 + col * row)) * B = 1 - X * (col * (row * B)) := by
      rw [Matrix.mul_add, Matrix.mul_one, sub_add_eq_sub_sub, Matrix.sub_mul, hB',
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [e', Matrix.mul_sub, Matrix.mul_one] at e
    calc Z = (Z - Z * (X * (col * (row * B)))) + Z * (X * (col * (row * B))) :=
          (sub_add_cancel _ _).symm
      _ = B + Z * (X * (col * (row * B))) := by rw [e]
  have hrc' : row * ((B - 1) * col) = row * (B * col) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hrc, sub_zero]
  set K := Z * (X * col) with hKdef
  have hK : K = (B - 1) * col + K * (row * (B * col)) := by
    calc K = (B + Z * (X * (col * (row * B)))) * (X * col) := by rw [hKdef, ← hZB]
      _ = (B * X) * col + K * (row * ((B * X) * col)) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc, hKdef]
      _ = (B - 1) * col + K * (row * (B * col)) := by rw [hBX, hrc']
  set Rm := row * (B * col) with hRm
  set r := Rm () ()
  have hR : Rm = Matrix.of fun _ _ => r := by
    ext a b; cases a; cases b; rfl
  have h1r : (1 : D) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  set E : Matrix Unit Unit D := Matrix.of fun _ _ => (1 - r)⁻¹ with hEdef
  have hE : (1 - Rm) * E = 1 := by
    ext a b; cases a; cases b
    simp [hR, hEdef, Matrix.mul_apply, Matrix.sub_apply, mul_inv_cancel₀ h1r]
  have hKE : K = (B - 1) * col * E := by
    have e : K * (1 - Rm) = (B - 1) * col := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      nth_rewrite 1 [hK]
      abel
    calc K = K * ((1 - Rm) * E) := by rw [hE, Matrix.mul_one]
      _ = (B - 1) * col * E := by rw [← Matrix.mul_assoc, e]
  have hfin : row * (Z * col) = Rm + Rm * (E * Rm) := by
    have e₁ : row * (Z * col) = Rm + (row * K) * Rm := by
      conv_lhs => rw [hZB]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hKdef, hRm]
    have e₂ : row * K = Rm * E := by
      rw [hKE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc row, hrc']
    rw [e₁, e₂, Matrix.mul_assoc]
  rw [hfin, hR]
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, hEdef,
    of_apply]
  have : r * (1 - r)⁻¹ = r * (1 - r)⁻¹ * ((1 - r) + r) := by rw [sub_add_cancel, mul_one]
  rw [this, mul_add, mul_assoc r (1 - r)⁻¹ (1 - r), inv_mul_cancel₀ h1r, mul_one, mul_assoc]

end SkewFields
