module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.TypeStar
public import TauCeti.Algebra.DualNumber.Convolution
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Regular.Pair
import all TauCeti.Algebra.AlgebraicGroup.Tangent.Basic
import all TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap

/-!
# Left Tangent Operator

Contract the first coordinate of comultiplication with a
counit-valued tangent. Naturality preserves the original coordinate kernel. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open scoped TensorProduct

variable {K A B : Type*} [Field K] [CommRing A] [HopfAlgebra K A]
  [CommRing B] [HopfAlgebra K B]

/-- The scalar-valued linear functional underlying a tangent. -/
def scalarTangentLinear
    (d : Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K)) : A →ₗ[K] K :=
  (TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K A K).toLinearMap.comp d.toLinearMap

/-- First-factor contraction of comultiplication. For matrix coordinates
this gives the row action XU.  -/
def leftTangentOperator
    (d : Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K)) : Module.End K A :=
  (TensorProduct.lid K A).toLinearMap.comp
    ((TensorProduct.map (scalarTangentLinear d) LinearMap.id).comp
      (Coalgebra.comul (R := K)))

/-- The coordinate map intertwines the original tangent operators. -/
theorem leftTangentOperator_natural
    (ρ : A →ₐc[K] B)
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) (a : A) :
    ρ (leftTangentOperator (TauCeti.derivationComp (B := K) ρ d) a) =
      leftTangentOperator d (ρ a) := by
  have ht (z : A ⊗[K] A) :
      ρ ((TensorProduct.lid K A)
        (TensorProduct.map
          (scalarTangentLinear (TauCeti.derivationComp (B := K) ρ d)) LinearMap.id z)) =
      (TensorProduct.lid K B)
        (TensorProduct.map (scalarTangentLinear d) LinearMap.id
          (TensorProduct.map ρ.toLinearMap ρ.toLinearMap z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.lid_tmul, map_smul]
      congr 1
    | add z w hz hw => simp only [map_add, hz, hw]
  change ρ ((TensorProduct.lid K A) (TensorProduct.map _ _ (Coalgebra.comul a))) =
    (TensorProduct.lid K B) (TensorProduct.map _ _ (Coalgebra.comul (ρ a)))
  rw [← CoalgHomClass.map_comp_comul_apply ρ a]
  exact ht _

/-- Invariance of the original defining kernel follows directly from
naturality. -/
theorem leftTangentOperator_preserves_kernel
    (ρ : A →ₐc[K] B)
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K))
    (a : A) (ha : ρ a = 0) :
    ρ (leftTangentOperator (TauCeti.derivationComp (B := K) ρ d) a) = 0 := by
  rw [leftTangentOperator_natural, ha, map_zero]

/-- Counit evaluation recovers the same tangent functional. -/
theorem counit_leftTangentOperator
    (d : Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K)) (a : A) :
    Coalgebra.counit (R := K) (leftTangentOperator d a) = scalarTangentLinear d a := by
  have ht (z : A ⊗[K] A) :
      Coalgebra.counit (R := K)
        ((TensorProduct.lid K A) (TensorProduct.map (scalarTangentLinear d) LinearMap.id z)) =
      scalarTangentLinear d ((TensorProduct.rid K A)
        ((Coalgebra.counit (R := K) : A →ₗ[K] K).lTensor A z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [mul_comm]
    | add z w hz hw => simp only [map_add, hz, hw]
  change Coalgebra.counit (R := K)
    ((TensorProduct.lid K A) (TensorProduct.map _ _ (Coalgebra.comul a))) = _
  rw [ht, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

end ReductiveGroups
