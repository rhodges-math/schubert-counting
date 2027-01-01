module

public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Faithful
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Nilpotent.Lemmas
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
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.Central.TensorProduct
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Center
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MonoidAlgebra.Ideal
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Products.Bifunctor
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Set.Pointwise.Support
public import Mathlib.Data.Sym.Card
public import Mathlib.Dynamics.Newton
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators
public import Mathlib.LinearAlgebra.SModEq.Pointwise
public import Mathlib.LinearAlgebra.SModEq.Pow
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Extension.Linear
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.Noetherian.OfPrime
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Injective
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.MoveAdd
public import Mathlib.Tactic.Observe
public import Mathlib.Tactic.Ring.NamePowerVars
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.Algebra.Algebra.Hom.Pi
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
public import TauCeti.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.Algebra.Subalgebra.Matrix
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.BigOperators.Finset.Filter
public import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
public import TauCeti.Algebra.BigOperators.Finset.Powerset
public import TauCeti.Algebra.BigOperators.Finset.Range
public import TauCeti.Algebra.BigOperators.Intervals
public import TauCeti.Algebra.BigOperators.Ring.Finset
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
public import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation
public import TauCeti.Algebra.Coalgebra.Subcomodule.PointsAction
public import TauCeti.Algebra.Exact.Pi
public import TauCeti.Algebra.Group.Action.SemiconjBy
public import TauCeti.Algebra.Group.Center
public import TauCeti.Algebra.Group.Pow
public import TauCeti.Algebra.Group.Semiconj
public import TauCeti.Algebra.Group.Torsion
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LinearMap.UnitSMul
public import TauCeti.Algebra.Module.LocalizedModule.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Algebra.Module.Submodule.Superfluous
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.Algebra.MvPolynomial.Degrees
public import TauCeti.Algebra.MvPolynomial.Division
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.MvPolynomial.Rename
public import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv
public import TauCeti.Algebra.Order.Antidiag.Finsupp.Multiples
public import TauCeti.Algebra.Order.BigOperators.Fin
public import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
public import TauCeti.Algebra.Order.GroupWithZero.Basic
public import TauCeti.Algebra.Polynomial.BigOperators
public import TauCeti.Algebra.Polynomial.Div
public import TauCeti.Algebra.Polynomial.DivX
public import TauCeti.Algebra.Polynomial.Eval.Degree
public import TauCeti.Algebra.Polynomial.LinearFactor.Basic
public import TauCeti.Algebra.Polynomial.QDerivative
public import TauCeti.Algebra.Polynomial.Taylor
public import TauCeti.Algebra.Ring.GeomSum
public import TauCeti.Algebra.Ring.Parity
public import TauCeti.Algebra.Ring.Semireal
public import TauCeti.Algebra.Star.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.EqToHom
public import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Basic
public import TauCeti.CategoryTheory.Thin
public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.Data.Fin.Parity
public import TauCeti.Data.Fin.PartialProd
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.Data.Finset.Basic
public import TauCeti.Data.Finset.Card
public import TauCeti.Data.Finset.Image
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.Sigma
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Data.Fintype.Card.Embedding
public import TauCeti.Data.List.TakeDrop
public import TauCeti.Data.List.Zip
public import TauCeti.Data.Matrix.Block
public import TauCeti.Data.Matrix.Mul
public import TauCeti.Data.Multiset.Fintype
public import TauCeti.Data.Nat.Carry
public import TauCeti.Data.Nat.Choose.Bounds
public import TauCeti.Data.Nat.Choose.Cast
public import TauCeti.Data.Nat.Periodic.Basic
public import TauCeti.Data.Set.PowersetCard
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.GroupTheory.Divisible.Basic
public import TauCeti.GroupTheory.Divisible.Extension
public import TauCeti.GroupTheory.Divisible.FactorialRoots
public import TauCeti.GroupTheory.GroupAction.Orbit.Basic
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.GroupTheory.Index.Exact
public import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup
public import TauCeti.GroupTheory.Perm.Basic
public import TauCeti.GroupTheory.QuotientGroup.Basic
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
public import TauCeti.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.Alternating.LinearDependent
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.LinearAlgebra.Charpoly.Nilpotent
public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.LinearAlgebra.Determinant.Prod
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Eigenspace.Commute
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
public import TauCeti.LinearAlgebra.Eigenspace.KernelChain
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.Eigenspace.Unipotent
public import TauCeti.LinearAlgebra.End.Adjoin
public import TauCeti.LinearAlgebra.End.Idempotent
public import TauCeti.LinearAlgebra.End.Nilpotent.Basic
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.LinearMap.BaseChange
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Adjugate
public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
public import TauCeti.LinearAlgebra.Matrix.Intertwining
public import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
public import TauCeti.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.Triangular.VanishesBelow
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Span.Basic
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Separation
public import TauCeti.LinearAlgebra.Trace.Basic
public import TauCeti.LinearAlgebra.Unimodular
public import TauCeti.Logic.Equiv.Basic
public import TauCeti.Logic.Equiv.Fin.Rotate
public import TauCeti.Order.CompactlyGenerated
public import TauCeti.Order.CompleteBooleanAlgebra
public import TauCeti.Order.Fin.Tuple
public import TauCeti.Order.Preorder.Finite
public import TauCeti.RepresentationTheory.AsAlgebraHom
public import TauCeti.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Finsupp
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
public import TauCeti.RepresentationTheory.Intertwining.Transport
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.LinearCharacter.Extension
public import TauCeti.RepresentationTheory.Quotient
public import TauCeti.RepresentationTheory.Rep.TensorShortExact
public import TauCeti.RepresentationTheory.Stabilizer
public import TauCeti.RingTheory.Adjoin.Unit
public import TauCeti.RingTheory.FiniteType.PointSeparation
public import TauCeti.RingTheory.Flat.Colinear
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Flat.Tower
public import TauCeti.RingTheory.GradedAlgebra.Basic
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Quotient.Coprime
public import TauCeti.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Localization.Annihilator
public import TauCeti.RingTheory.Localization.Module.TensorProduct
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPowerSeries.Order
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.Nilpotent.Pi
public import TauCeti.RingTheory.Polynomial.Nilpotent
public import TauCeti.RingTheory.Polynomial.Opposites
public import TauCeti.RingTheory.Polynomial.Truncated.Basic
public import TauCeti.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.PowerSeries.Jacobson
public import TauCeti.RingTheory.PowerSeries.Order
public import TauCeti.RingTheory.PowerSeries.Trunc
public import TauCeti.RingTheory.QuasiFinite.Basic
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.RootsOfUnity.Orthogonality
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer
public import TauCeti.RingTheory.Semisimple.Schur
public import TauCeti.RingTheory.SimpleModule.Endomorphism
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.LiftEquiv
public import TauCeti.RingTheory.TensorProduct.Quotient
public import TauCeti.SetTheory.Cardinal.Finite
public import TauCeti.Topology.Discrete
public import TauCeti.Topology.Sheaves.Presheaf
public import TauCeti.Topology.Sheaves.SheafCondition.Sites
import all TauCeti.Algebra.AlgebraicGroup.Hopf.Map

/-!
# Faithful Matrix Unipotence

A faithful coordinate representation detects unipotence of
original affine-group points from its evaluated matrix. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups
open WithConv Module

universe u
variable {K B L : Type u} [Field K] [CommRing B] [HopfAlgebra K B]
  [Field L] [Algebra K L] [PerfectField L]

omit [PerfectField L] in
private theorem faithfulComodule_endOfPoint_matrix
    (M : TauCeti.FGComoduleCat K B) (n : ℕ) (b : Basis (Fin n) K M)
    (g : WithConv (B →ₐ[K] L)) :
    LinearMap.toMatrix (b.baseChange L) (b.baseChange L)
      (TauCeti.Comodule.endOfPoint M g.ofConv) =
      (TauCeti.Comodule.coefficientMatrix (C := B) b).map g.ofConv :=
  TauCeti.Comodule.toMatrix_endOfPoint b g.ofConv

/-- The matrix of a faithful finite comodule detects unipotence of
every original-group point over a perfect value field. Surjectivity of its
coordinate morphism proves faithfulness rather than assuming it. -/
theorem FaithfulMatrixUnipotence.isUnipotentPoint_matrix_nilpotent
    (M : TauCeti.FGComoduleCat.{u,u,u} K B) (n : ℕ) (b : Basis (Fin n) K M)
    (hρ : Function.Surjective (TauCeti.Comodule.coordinateBialgHom (H := B) b))
    (g : WithConv (B →ₐ[K] L))
    (h : IsNilpotent (((TauCeti.GeneralLinear.pointsMulEquiv n
      (BialgHom.mapDomain (TauCeti.Comodule.coordinateBialgHom (H := B) b) g) :
        Matrix (Fin n) (Fin n) L) - 1))) :
    TauCeti.HopfAlgebra.IsUnipotentPoint g := by
  have hM : TauCeti.Comodule.IsFaithful (k := K) (H := B) (V := M) :=
    (TauCeti.Comodule.isFaithful_iff_isClosedImmersion_coordinateGroupSchemeHom b).mpr
      ((TauCeti.Comodule.isClosedImmersion_coordinateGroupSchemeHom_iff b).mpr hρ)
  have hmat : LinearMap.toMatrix (b.baseChange L) (b.baseChange L)
      (TauCeti.Comodule.endOfPoint M g.ofConv) =
      (TauCeti.GeneralLinear.pointsMulEquiv n
        (BialgHom.mapDomain (TauCeti.Comodule.coordinateBialgHom (H := B) b) g) :
          Matrix (Fin n) (Fin n) L) := by
    rw [faithfulComodule_endOfPoint_matrix]
    symm
    exact AlgHom.pointsMulEquiv_comp_coordinateBialgHom g.ofConv b
  have hlinear : IsNilpotent (TauCeti.Comodule.endOfPoint M g.ofConv - 1) := by
    apply (IsNilpotent.map_iff
      (LinearMap.toMatrixAlgEquiv (b.baseChange L)).injective).mp
    have hsub := (LinearMap.toMatrixAlgEquiv (b.baseChange L)).map_sub
      (TauCeti.Comodule.endOfPoint M g.ofConv) 1
    change (LinearMap.toMatrixAlgEquiv (b.baseChange L))
        (TauCeti.Comodule.endOfPoint M g.ofConv - 1) =
        (LinearMap.toMatrixAlgEquiv (b.baseChange L))
          (TauCeti.Comodule.endOfPoint M g.ofConv) -
        (LinearMap.toMatrixAlgEquiv (b.baseChange L)) 1 at hsub
    have hcalc : (LinearMap.toMatrixAlgEquiv (b.baseChange L))
        (TauCeti.Comodule.endOfPoint M g.ofConv - 1) =
        (LinearMap.toMatrixAlgEquiv (b.baseChange L))
          (TauCeti.Comodule.endOfPoint M g.ofConv) - 1 := by
      simpa only [map_one] using hsub
    rw [hcalc]
    change IsNilpotent (LinearMap.toMatrix (b.baseChange L) (b.baseChange L)
      (TauCeti.Comodule.endOfPoint M g.ofConv) - 1)
    rw [hmat]
    exact h
  apply (TauCeti.HopfAlgebra.isUnipotentPoint_iff_isUnipotent_pointsAction_of_isFaithful
    M hM g).mpr
  apply (LinearMap.GeneralLinearGroup.isUnipotent_ofLinearEquiv_iff
    (TauCeti.Comodule.pointsAction M g)).mpr
  simpa only [TauCeti.Comodule.pointsAction_toLinearMap] using hlinear

end ReductiveGroups
