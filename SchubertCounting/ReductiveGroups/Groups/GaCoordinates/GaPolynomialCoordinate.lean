module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import Mathlib.Algebra.MvPolynomial.Equiv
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
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Products.Bifunctor
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.SModEq.Pointwise
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Extension.Cotangent.Free
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Injective
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Smooth.Pi
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Unramified.Pi
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Observe
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Basic
public import TauCeti.CategoryTheory.Thin
public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.Data.Finset.Image
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Order.CompleteBooleanAlgebra
public import TauCeti.RingTheory.Flat.Tower
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Localization.Annihilator
public import TauCeti.RingTheory.Localization.Module.TensorProduct
public import TauCeti.RingTheory.QuasiFinite.Basic
public import TauCeti.RingTheory.TensorProduct.LiftEquiv
public import TauCeti.Topology.Sheaves.Presheaf
public import TauCeti.Topology.Sheaves.SheafCondition.Sites

/-!
# Ga Polynomial Coordinate

The rank-one symmetric coordinate algebra in ordinary polynomial coordinates. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable (K : Type*) [CommRing K]

/-- The `K`-algebra isomorphism between the additive group's coordinate algebra `SymmetricAlgebra K
K` and the polynomial ring `K[X]`, sending `SymmetricAlgebra.ι K K 1` to `X`. -/
def gaPolynomialEquiv : SymmetricAlgebra K K ≃ₐ[K] Polynomial K :=
  (TauCeti.AdditiveGroup.coordinateAlgEquiv K).trans
    (MvPolynomial.uniqueAlgEquiv K (TauCeti.AdditiveGroup.CoordinateIndex))

/-- The equality is

```lean
gaPolynomialEquiv K (SymmetricAlgebra.ι K K 1) = Polynomial.X
```
-/
@[simp]
theorem gaPolynomialEquiv_generator :
    gaPolynomialEquiv K (SymmetricAlgebra.ι K K 1) = Polynomial.X := by
  simp [gaPolynomialEquiv]

/-- Evaluating ordinary polynomial coordinates at `t` is the
additive-group point with parameter `t`. -/
theorem gaPolynomialEquiv_eval_point (t : K) (a : SymmetricAlgebra K K) :
    (gaPolynomialEquiv K a).eval t =
      ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := K) (A := K)).symm
        (Multiplicative.ofAdd t)).ofConv a := by
  let f : SymmetricAlgebra K K →ₐ[K] K :=
    (Polynomial.aeval t).comp (gaPolynomialEquiv K).toAlgHom
  let g : SymmetricAlgebra K K →ₐ[K] K :=
    ((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := K) (A := K)).symm
      (Multiplicative.ofAdd t)).ofConv
  have hfg : f = g := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro x
    have hι : SymmetricAlgebra.ι K K x =
        x • SymmetricAlgebra.ι K K 1 := by
      simpa only [smul_eq_mul, mul_one] using
        (map_smul (SymmetricAlgebra.ι K K) x (1 : K))
    have hgen : f (SymmetricAlgebra.ι K K 1) =
        g (SymmetricAlgebra.ι K K 1) := by
      simp [f, g, gaPolynomialEquiv_generator,
        TauCeti.AdditiveGroup.gaPointsMulEquiv_symm_apply_ι]
    change f (SymmetricAlgebra.ι K K x) = g (SymmetricAlgebra.ι K K x)
    rw [hι, map_smul, map_smul, hgen]
  exact congrArg (fun h : SymmetricAlgebra K K →ₐ[K] K => h a) hfg

end ReductiveGroups
