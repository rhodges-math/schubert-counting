module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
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
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Bases from finite dual families

## Main definitions

* `basisOfDualFamily` turns a finite biorthogonal vector family into a basis when
  a basis indexed by the same finite type is already available.

## Implementation notes

A left inverse on a finite free module over a commutative ring is a right inverse.
This applies also to the zero ring and does not require a field or a domain.
-/

@[expose] public section

namespace SchubertPolynomial

noncomputable section

open scoped Classical

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

/-- The linear map sending `x` to the vector whose `b`-coordinates are the values `f i x`. -/
def dualReconstruction (b : Module.Basis ι R M) (f : ι → M →ₗ[R] R) :
    M →ₗ[R] M :=
  b.equivFun.symm.toLinearMap.comp (LinearMap.pi f)

/-- For a family `v` biorthogonal to `f`, `dualReconstruction b f` is a left inverse of the
linear map sending `b i` to `v i`. -/
theorem dual_left_inverse (b : Module.Basis ι R M) (v : ι → M)
    (f : ι → M →ₗ[R] R) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0) :
    (dualReconstruction b f).comp (b.constr R v) = LinearMap.id := by
  apply b.ext
  intro j
  apply b.equivFun.injective
  ext i
  simp [dualReconstruction, hf, Module.Basis.equivFun_self]

/-- A family biorthogonal to a family of functionals gives a linear automorphism sending `b i`
to `v i`. -/
def dualFamilyEquiv (b : Module.Basis ι R M) (v : ι → M)
    (f : ι → M →ₗ[R] R) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0) :
    M ≃ₗ[R] M := by
  letI : Module.Free R M := Module.Free.of_basis b
  letI : Module.Finite R M := Module.Finite.of_basis b
  have hleft := dual_left_inverse b v f hf
  have hright := (LinearMap.comp_eq_id_comm R M).mp hleft
  exact LinearEquiv.ofLinearMap (b.constr R v) (dualReconstruction b f) hright hleft

/-- A finite vector family with a biorthogonal functional family is a basis whenever
the module has a basis indexed by the same finite type. -/
def basisOfDualFamily (b : Module.Basis ι R M) (v : ι → M)
    (f : ι → M →ₗ[R] R) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0) :
    Module.Basis ι R M :=
  b.map (dualFamilyEquiv b v f hf)

/-- The basis constructed from a biorthogonal family has the prescribed vectors. -/
@[simp] theorem basisOfDualFamily_apply (b : Module.Basis ι R M) (v : ι → M)
    (f : ι → M →ₗ[R] R) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0) (i : ι) :
    basisOfDualFamily b v f hf i = v i := by
  simp [basisOfDualFamily, dualFamilyEquiv]

/-- The coordinates of the basis constructed from a biorthogonal family are its
prescribed functionals. -/
@[simp] theorem basisOfDualFamily_repr (b : Module.Basis ι R M) (v : ι → M)
    (f : ι → M →ₗ[R] R) (hf : ∀ i j, f i (v j) = if i = j then 1 else 0)
    (p : M) (i : ι) : (basisOfDualFamily b v f hf).repr p i = f i p := by
  change b.repr ((dualFamilyEquiv b v f hf).symm p) i = f i p
  change b.equivFun (dualReconstruction b f p) i = f i p
  simp [dualReconstruction, Finsupp.single_apply]

end

end SchubertPolynomial
