module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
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
public import Mathlib.RingTheory.Congruence.Hom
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
import all TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Adjoint Differential Naturality

Differentials of affine group morphisms commute with the adjoint action. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

open WithConv

variable {K A A' : Type*} [Field K]
  [CommRing A] [HopfAlgebra K A]
  [CommRing A'] [HopfAlgebra K A']

/-- The equality is

```lean
TauCeti.derivationComp (B := K) φ
      (Derivation.adDerivation K
        ((TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A K).symm g) d) =
    Derivation.adDerivation K
      ((TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A' K).symm
        (BialgHom.mapDomain φ g))
      (TauCeti.derivationComp (B := K) φ d)
```
-/
theorem derivationComp_adDerivation
    (φ : A' →ₐc[K] A) (g : WithConv (A →ₐ[K] K))
    (d : Derivation K A (TauCeti.Bialgebra.CounitAlgebra K A K)) :
    TauCeti.derivationComp (B := K) φ
      (Derivation.adDerivation K
        ((TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A K).symm g) d) =
    Derivation.adDerivation K
      ((TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A' K).symm
        (BialgHom.mapDomain φ g))
      (TauCeti.derivationComp (B := K) φ d) := by
  let ga := (TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A K).symm g
  let gb := (TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A' K).symm
    (BialgHom.mapDomain φ g)
  have hga (a : A) : ga.ofConv a = g.ofConv a := by
    simp [ga, TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv_symm_apply,
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]
    rfl
  have hgb (a : A') : gb.ofConv a = g.ofConv (φ a) := by
    simp [gb,
      TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv_symm_apply,
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]
    rfl
  have hginv (a : A') : (gb⁻¹).ofConv a = (ga⁻¹).ofConv (φ a) := by
    have ha : ga⁻¹ =
        (TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A K).symm (g⁻¹) := by
      exact (map_inv (TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A K).symm g).symm
    have hb : gb⁻¹ =
        (TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A' K).symm
          ((BialgHom.mapDomain φ g)⁻¹) := by
      exact (map_inv (TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv K A' K).symm
        (BialgHom.mapDomain φ g)).symm
    rw [ha, hb]
    simp only [TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv_symm_apply]
    change ((BialgHom.mapDomain φ g)⁻¹).ofConv a = (g⁻¹).ofConv (φ a)
    rw [← map_inv (BialgHom.mapDomain φ) g]
    rfl
  have hpre_g : ga.ofConv.toLinearMap.comp
      (φ : A' →ₐ[K] A).toLinearMap = gb.ofConv.toLinearMap := by
    ext a
    exact (hga (φ a)).trans (hgb a).symm
  have hpre_d : (d : A →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K A K).comp
      (φ : A' →ₐ[K] A).toLinearMap =
        (TauCeti.derivationComp (B := K) φ d :
          A' →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K A' K) := by
    ext a
    exact (TauCeti.derivationComp_apply φ d a).symm
  have hpre_inv : (ga⁻¹).ofConv.toLinearMap.comp
      (φ : A' →ₐ[K] A).toLinearMap = (gb⁻¹).ofConv.toLinearMap := by
    ext a
    exact (hginv a).symm
  have hφ : (φ : A' →ₐ[K] A).toLinearMap =
      φ.toCoalgHom.toLinearMap := by
    rw [CoalgHom.toLinearMap_eq_ofClass]
    exact BialgHom.toAlgHom_toLinearMap φ
  have htri :
      (toConv ga.ofConv.toLinearMap *
          toConv (d : A →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K A K) *
          toConv (ga⁻¹).ofConv.toLinearMap).ofConv.comp
            (φ : A' →ₐ[K] A).toLinearMap =
        (toConv gb.ofConv.toLinearMap *
          toConv (TauCeti.derivationComp (B := K) φ d :
            A' →ₗ[K] TauCeti.Bialgebra.CounitAlgebra K A' K) *
          toConv (gb⁻¹).ofConv.toLinearMap).ofConv := by
    rw [hφ, LinearMap.convMul_comp_coalgHom_distrib]
    rw [LinearMap.convMul_comp_coalgHom_distrib]
    rw [← hφ, hpre_g, hpre_d, hpre_inv]
    simp only [toConv_ofConv]
    rfl
  apply Derivation.ext
  intro a
  rw [TauCeti.derivationComp_apply]
  rw [Derivation.adDerivation_apply, Derivation.adDerivation_apply]
  exact DFunLike.congr_fun htri a

end ReductiveGroups
