module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import Mathlib.Algebra.Group.Units.Hom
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
public import Batteries.Data.List.Pairwise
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Point Convolution Units

Affine-group points embed as units of the convolution algebra
of linear maps. This transfers group commutator words to ring calculations. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open WithConv

variable {K B A : Type*} [Field K] [CommRing B] [HopfAlgebra K B]
  [CommRing A] [Algebra K A]

/-- The monoid homomorphism regarding a point `B →ₐ[K] A` of the affine group as a linear map `B
→ₗ[K] A`, with both sides under convolution. -/
def pointConvolutionLinear :
    WithConv (B →ₐ[K] A) →* WithConv (B →ₗ[K] A) where
  toFun p := toConv p.ofConv.toLinearMap
  map_one' := AlgHom.toLinearMap_convOne
  map_mul' p q := AlgHom.toLinearMap_convMul p q

/-- The monoid homomorphism sending a point `B →ₐ[K] A` of the affine group to the corresponding
unit of the convolution algebra of linear maps `B →ₗ[K] A`. -/
def pointConvolutionUnits :
    WithConv (B →ₐ[K] A) →* (WithConv (B →ₗ[K] A))ˣ :=
  (pointConvolutionLinear (K := K) (B := B) (A := A)).toHomUnits

/-- The equality is

```lean
((pointConvolutionUnits (K := K) (B := B) (A := A) p :
      (WithConv (B →ₗ[K] A))ˣ) : WithConv (B →ₗ[K] A)) =
        toConv p.ofConv.toLinearMap
```
-/
@[simp] theorem pointConvolutionUnits_val (p : WithConv (B →ₐ[K] A)) :
    ((pointConvolutionUnits (K := K) (B := B) (A := A) p :
      (WithConv (B →ₗ[K] A))ˣ) : WithConv (B →ₗ[K] A)) =
        toConv p.ofConv.toLinearMap := rfl

end ReductiveGroups
