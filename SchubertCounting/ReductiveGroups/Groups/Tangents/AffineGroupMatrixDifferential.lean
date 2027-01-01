module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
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
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MonoidAlgebra.Ideal
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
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
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.PID
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators
public import Mathlib.LinearAlgebra.SModEq.Pointwise
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.Extension.Cotangent.BaseChange
public import Mathlib.RingTheory.Extension.Cotangent.Free
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.LocalProperties.Invertible
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Smooth.Pi
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Unramified.Pi
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.MoveAdd
public import Mathlib.Tactic.Observe
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Algebra.Subalgebra.Equalizer
public import TauCeti.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.Algebra.Subalgebra.Matrix
public import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.ComoduleAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Antipode
public import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.DualNumber.Convolution
public import TauCeti.Algebra.Group.Coprime
public import TauCeti.Algebra.Group.Pow
public import TauCeti.Algebra.Group.Semiconj
public import TauCeti.Algebra.Group.Torsion
public import TauCeti.Algebra.GroupWithZero.Pi
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Lie.Subalgebra.Automorphism
public import TauCeti.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Invariant
public import TauCeti.Algebra.Module.Submodule.Ker
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.MvPolynomial.Division
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Commutator
public import TauCeti.Algebra.Star.Basic
public import TauCeti.Algebra.TensorProduct.CommonOverfield
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Basic
public import TauCeti.CategoryTheory.Thin
public import TauCeti.Data.DFinsupp.ExtendDomain
public import TauCeti.Data.Fin.Parity
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.Data.Finset.Image
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Data.Matrix.Block
public import TauCeti.Data.Matrix.Mul
public import TauCeti.Data.Multiset.Fintype
public import TauCeti.Data.Nat.Carry
public import TauCeti.Data.Nat.Choose.Basic
public import TauCeti.Data.Nat.Periodic.Basic
public import TauCeti.GroupTheory.GroupAction.Closure
public import TauCeti.GroupTheory.GroupAction.Orbit.Basic
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.GroupTheory.Perm.Basic
public import TauCeti.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.Alternating.LinearDependent
public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.LinearAlgebra.Determinant.Prod
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.End.Basic
public import TauCeti.LinearAlgebra.End.LocallyNilpotent
public import TauCeti.LinearAlgebra.End.OrderTwoThree
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
public import TauCeti.LinearAlgebra.Matrix.Intertwining
public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.QuadraticForm.Even
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Compl
public import TauCeti.LinearAlgebra.Submodule.Independent
public import TauCeti.LinearAlgebra.Submodule.Pi.Coordinate
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Separation
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.LinearAlgebra.Trace.Basic
public import TauCeti.LinearAlgebra.Trace.Idempotent
public import TauCeti.Logic.Equiv.Basic
public import TauCeti.Logic.Equiv.Set
public import TauCeti.Order.CompleteBooleanAlgebra
public import TauCeti.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.LocallyNilpotent
public import TauCeti.RingTheory.Derivation.Nilpotent
public import TauCeti.RingTheory.FiniteType.Tensor.Product
public import TauCeti.RingTheory.Flat.Descent
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Flat.Tower
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Operations.TriangularProduct
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Idempotents.RootOfOne
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.Localization.Annihilator
public import TauCeti.RingTheory.Localization.Ideal
public import TauCeti.RingTheory.Localization.Module.TensorProduct
public import TauCeti.RingTheory.Localization.Pi
public import TauCeti.RingTheory.Localization.TensorProduct
public import TauCeti.RingTheory.MvPolynomial.Binomial.Support
public import TauCeti.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.Polynomial.Nilpotent
public import TauCeti.RingTheory.QuasiFinite.Basic
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.RingHom.SquareZero
public import TauCeti.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.Support.Basic
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.LiftEquiv
public import TauCeti.RingTheory.TensorProduct.Reduced
public import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.Sheaves.Presheaf
public import TauCeti.Topology.Sheaves.SheafCondition.Sites

/-!
# Affine Group Matrix Differential

The differential of a coordinate representation of an affine group in `GLₙ`. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K B : Type*} [Field K] [CommRing B] [Bialgebra K B]

/-- The tangent Lie map of a coordinate bialgebra representation. -/
def affineGroupMatrixDifferential (n : ℕ)
    (ρ : TauCeti.GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] B) :
    Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K) →ₗ⁅K⁆
      Matrix (Fin n) (Fin n) K :=
  (TauCeti.GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) n).toLieHom.comp
    (TauCeti.derivationCompLieHom (B := K) ρ)

/-- The equality is

```lean
affineGroupMatrixDifferential n ρ d =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := K) ρ d)
```
-/
@[simp] theorem affineGroupMatrixDifferential_apply (n : ℕ)
    (ρ : TauCeti.GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] B)
    (d : Derivation K B (TauCeti.Bialgebra.CounitAlgebra K B K)) :
    affineGroupMatrixDifferential n ρ d =
      TauCeti.GeneralLinear.tangentMatrix n (TauCeti.derivationComp (B := K) ρ d) := by
  simp [affineGroupMatrixDifferential]

/-- A surjective coordinate map has injective differential. -/
theorem AffineGroupMatrixDifferential.injective_of_surjective (n : ℕ)
    (ρ : TauCeti.GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] B)
    (hρ : Function.Surjective ρ) :
    Function.Injective (affineGroupMatrixDifferential n ρ) := by
  intro d e h
  apply TauCeti.derivationCompLieHom_injective_of_surjective (B := K) ρ hρ
  exact (TauCeti.GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) n).injective
    (by simpa [affineGroupMatrixDifferential] using h)

end ReductiveGroups
