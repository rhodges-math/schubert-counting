module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.RingTheory.MatrixPolynomialAlgebra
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
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Polynomial One Parameter Recurrence

Coefficients of polynomial one-parameter matrix groups. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open Polynomial

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

private def entryPoly (p : Polynomial (Matrix ι ι K)) (i j : ι) : Polynomial K :=
  matPolyEquiv.symm p i j

omit [CharZero K] in
private theorem entryPoly_coeff (p : Polynomial (Matrix ι ι K)) (i j : ι) (n : ℕ) :
    (entryPoly p i j).coeff n = (p.coeff n) i j := by
  simp [entryPoly]

omit [CharZero K] in
private theorem entryPoly_eval (p : Polynomial (Matrix ι ι K)) (i j : ι) (t : K) :
    (entryPoly p i j).eval t =
      (p.eval₂ (RingHom.id _) (algebraMap K (Matrix ι ι K) t)) i j := by
  have hscalar : algebraMap K (Matrix ι ι K) t = Matrix.scalar ι t := by
    ext a b
    simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hscalar]
  simpa only [entryPoly, Polynomial.eval₂_id, Matrix.map_apply] using
    congrArg (fun M : Matrix ι ι K => M i j) (matPolyEquiv_symm_map_eval p t)

/-- The additive-parameter group law forces the ordinary exponential
coefficient recurrence, in matrix multiplication order. -/
theorem PolynomialOneParameterRecurrence.one_parameter_coeff_recurrence
    (p : Polynomial (Matrix ι ι K))
    (hadd : ∀ t s : K,
      p.eval₂ (RingHom.id _) (algebraMap K (Matrix ι ι K) (t + s)) =
        p.eval₂ (RingHom.id _) (algebraMap K (Matrix ι ι K) t) *
          p.eval₂ (RingHom.id _) (algebraMap K (Matrix ι ι K) s))
    (n : ℕ) :
    (n + 1 : K) • p.coeff (n + 1) = p.coeff n * p.coeff 1 := by
  let P (t : K) : Matrix ι ι K :=
    p.eval₂ (RingHom.id _) (algebraMap K (Matrix ι ι K) t)
  let q (i j : ι) : Polynomial K := entryPoly p i j
  have hp (i j : ι) (t : K) : (q i j).eval t = P t i j :=
    entryPoly_eval p i j t
  have hshift (t : K) (i j : ι) :
      Polynomial.taylor t (q i j) =
        ∑ a : ι, Polynomial.C (P t i a) * q a j := by
    apply Polynomial.funext
    intro s
    calc
      (Polynomial.taylor t (q i j)).eval s = P (s + t) i j := by
        rw [Polynomial.taylor_eval, hp]
      _ = (P t * P s) i j := by
        rw [add_comm]
        exact congrArg (fun M : Matrix ι ι K => M i j) (hadd t s)
      _ = ∑ a : ι, P t i a * (q a j).eval s := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun a _ => by rw [hp])
      _ = (∑ a : ι, Polynomial.C (P t i a) * q a j).eval s := by
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_C_mul]
  have hfirst (t : K) (i j : ι) :
      (q i j).derivative.eval t = (P t * p.coeff 1) i j := by
    have h := congrArg (fun z : Polynomial K => z.coeff 1) (hshift t i j)
    simpa [Polynomial.coeff_C_mul,
      Matrix.mul_apply, q, entryPoly_coeff] using h
  have hderiv (i j : ι) :
      (q i j).derivative =
        ∑ a : ι, q i a * Polynomial.C ((p.coeff 1) a j) := by
    apply Polynomial.funext
    intro t
    calc
      (q i j).derivative.eval t = (P t * p.coeff 1) i j := hfirst t i j
      _ = ∑ a : ι, (q i a).eval t * (p.coeff 1) a j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun a _ => by rw [hp])
      _ = (∑ a : ι, q i a * Polynomial.C ((p.coeff 1) a j)).eval t := by
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  ext i j
  have h := congrArg (fun z : Polynomial K => z.coeff n) (hderiv i j)
  simpa [Polynomial.coeff_derivative,
    Polynomial.coeff_mul_C, Matrix.mul_apply, q, entryPoly_coeff,
    Matrix.smul_apply, smul_eq_mul, mul_comm] using h

end ReductiveGroups
