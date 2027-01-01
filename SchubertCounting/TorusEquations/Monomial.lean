module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
public import Batteries.Data.List.Count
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
public import Init.Data.Repr
public import Lean.Compiler.IR.CompilerM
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
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Monomial maps of a torus

For a commutative group `M` (in practice the units `Kˣ` of a field) and an integer matrix `P`
with rows indexed by `m` and columns by `n`, the monomial map sends `x : n → M` to
`x ^ P : m → M`, `(x ^ P) i = ∏ j, x j ^ P i j`.

The monomial map of a product of matrices is the composite of the monomial maps, and the
identity matrix gives the identity. Hence an invertible integer matrix gives an automorphism
of the torus `n → M`: these are the monomial changes of torus coordinates.
-/

@[expose] public section

namespace TorusEquations

open Matrix

variable {M : Type*} [CommGroup M]

/-- A power with exponent a finite sum is the product of the powers. -/
theorem zpow_finset_sum {ι : Type*} (s : Finset ι) (a : M) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, zpow_add, ih]

variable {l m n : Type*} [Fintype n]

/-- The monomial map `x ↦ x ^ P`, with `(x ^ P) i = ∏ j, x j ^ P i j`. -/
def monomialMap (P : Matrix m n ℤ) (x : n → M) : m → M := fun i => ∏ j, x j ^ P i j

/-- The coordinates of `x ^ P`. -/
theorem monomialMap_apply (P : Matrix m n ℤ) (x : n → M) (i : m) :
    monomialMap P x i = ∏ j, x j ^ P i j := rfl

/-- The monomial map is a group homomorphism of tori. -/
def monomialHom (P : Matrix m n ℤ) : (n → M) →* (m → M) where
  toFun := monomialMap P
  map_one' := by funext i; simp [monomialMap]
  map_mul' x y := by funext i; simp [monomialMap, mul_zpow, Finset.prod_mul_distrib]

/-- The homomorphism `monomialHom P` is the monomial map of `P`. -/
@[simp] theorem monomialHom_apply (P : Matrix m n ℤ) (x : n → M) :
    monomialHom P x = monomialMap P x := rfl

/-- The monomial map of a product of matrices is the composite of the monomial maps. -/
theorem monomialMap_mul [Fintype m] (P : Matrix l m ℤ) (Q : Matrix m n ℤ) (x : n → M) :
    monomialMap (P * Q) x = monomialMap P (monomialMap Q x) := by
  funext i
  simp only [monomialMap, Matrix.mul_apply]
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [zpow_finset_sum]
  exact Finset.prod_congr rfl fun j _ => by rw [mul_comm]

/-- The identity matrix gives the identity monomial map. -/
theorem monomialMap_one [DecidableEq n] (x : n → M) : monomialMap (1 : Matrix n n ℤ) x = x := by
  funext i
  rw [monomialMap, Finset.prod_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne' hj])
    (by simp)]
  simp

/-- A diagonal matrix gives the coordinatewise powers. -/
theorem monomialMap_diagonal [DecidableEq n] (δ : n → ℤ) (x : n → M) (i : n) :
    monomialMap (Matrix.diagonal δ) x i = x i ^ δ i := by
  rw [monomialMap, Finset.prod_eq_single i
    (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]) (by simp)]
  simp

variable [DecidableEq n]

/-- An invertible integer matrix gives an automorphism of the torus, a monomial change of
coordinates. -/
def monomialEquiv (U : GL n ℤ) : (n → M) ≃* (n → M) where
  toFun := monomialMap (U : Matrix n n ℤ)
  invFun := monomialMap (↑U⁻¹ : Matrix n n ℤ)
  left_inv x := by
    rw [← monomialMap_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, monomialMap_one]
  right_inv x := by
    rw [← monomialMap_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, monomialMap_one]
  map_mul' x y := (monomialHom (U : Matrix n n ℤ)).map_mul x y

/-- The automorphism `monomialEquiv U` is the monomial map of `U`. -/
@[simp] theorem monomialEquiv_apply (U : GL n ℤ) (x : n → M) :
    monomialEquiv U x = monomialMap (U : Matrix n n ℤ) x := rfl

end TorusEquations
