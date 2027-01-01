module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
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
public import Batteries.Data.Fin.Fold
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
public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.EqualizerPushout
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.Algebra.Central.TensorProduct
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Center
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Group.Subgroup
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Hom.Units
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.AlgebraicGeometry.EffectiveEpi
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Adjunction.ParametrizedLimits
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.EffectiveEpi.Preserves
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.WeaklyInitial
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.CategoryTheory.Limits.Final.Connected
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Products.Bifunctor
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Preserves
public import Mathlib.CategoryTheory.Subobject.Comma
public import Mathlib.CategoryTheory.Types.Epimorphisms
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
public import Mathlib.Data.Set.Pointwise.Support
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.Perm.Closure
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
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Extension.Cotangent.BaseChange
public import Mathlib.RingTheory.Extension.Cotangent.Free
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Smooth.Pi
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.RingTheory.TensorProduct.DirectLimitFG
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Unramified.Pi
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.MoveAdd
public import Mathlib.Tactic.Observe
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Category.TopCat.EffectiveEpi
public import Mathlib.Topology.Connected.CardComponents
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.PUnit
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.Algebra.Algebra.Pi
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
public import TauCeti.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.Algebra.Subalgebra.Matrix
public import TauCeti.Algebra.Algebra.Tower
public import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Descent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
public import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike.Coefficient
public import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExtensionByZero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Composition
public import TauCeti.Algebra.Coalgebra.Cocommutative
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
public import TauCeti.Algebra.Coalgebra.Finsupp.Coderivation
public import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Coalgebra.MonoidAlgebra
public import TauCeti.Algebra.Coalgebra.Subcomodule.PointSeparation
public import TauCeti.Algebra.DirectSum.IsCompl
public import TauCeti.Algebra.DualNumber.Convolution
public import TauCeti.Algebra.Exact.Pi
public import TauCeti.Algebra.Group.Action.Pow
public import TauCeti.Algebra.Group.Action.SemiconjBy
public import TauCeti.Algebra.Group.Center
public import TauCeti.Algebra.Group.Coprime
public import TauCeti.Algebra.Group.Pow
public import TauCeti.Algebra.Group.Semiconj
public import TauCeti.Algebra.Group.Torsion
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
public import TauCeti.Algebra.GroupWithZero.Pi
public import TauCeti.Algebra.Homology.Opposite
public import TauCeti.Algebra.Homology.ShortComplex.Exact
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Connected
public import TauCeti.Algebra.HopfAlgebra.TensorShear
public import TauCeti.Algebra.Lie.Submodule.Finrank
public import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.Algebra.Module.LinearMap.EndQuotient
public import TauCeti.Algebra.Module.LinearMap.UnitSMul
public import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Module.Projective.LinearMap
public import TauCeti.Algebra.Module.Submodule.Map
public import TauCeti.Algebra.Module.Submodule.Superfluous
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
public import TauCeti.Algebra.Ring.Idempotent.Basic
public import TauCeti.Algebra.Star.Basic
public import TauCeti.Algebra.TensorProduct.CommonOverfield
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.AugmentationPoint.ConnectedComponent
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteScheme
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.Epi
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.RationalPoint.Affine
public import TauCeti.AlgebraicGeometry.Restrict
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
public import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Abelian.Exact
public import TauCeti.CategoryTheory.Abelian.Images
public import TauCeti.CategoryTheory.Functor.Basic
public import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
public import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
public import TauCeti.CategoryTheory.Linear.Endomorphism
public import TauCeti.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Closed.Naturality
public import TauCeti.CategoryTheory.Monoidal.Grp.Basic
public import TauCeti.CategoryTheory.Monoidal.Limits
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Sites.Grothendieck
public import TauCeti.CategoryTheory.Sites.Hypercover.One
public import TauCeti.CategoryTheory.Sites.Subcanonical
public import TauCeti.CategoryTheory.Thin
public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.Data.Fin.Parity
public import TauCeti.Data.Fin.PartialProd
public import TauCeti.Data.Fin.SuccAbove
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.Data.Finset.Image
public import TauCeti.Data.Finsupp.MapDomain
public import TauCeti.Data.List.TakeDrop
public import TauCeti.Data.List.Zip
public import TauCeti.Data.Matrix.Block
public import TauCeti.Data.Matrix.Mul
public import TauCeti.Data.Multiset.Fintype
public import TauCeti.Data.Nat.Carry
public import TauCeti.Data.Nat.Periodic.Basic
public import TauCeti.Data.Set.Lattice
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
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
public import TauCeti.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.Alternating.LinearDependent
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.LinearAlgebra.Determinant.Prod
public import TauCeti.LinearAlgebra.Dimension.FinrankOne
public import TauCeti.LinearAlgebra.DirectSum.Finsupp
public import TauCeti.LinearAlgebra.Dual.Divisibility
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
public import TauCeti.LinearAlgebra.Eigenspace.KernelChain
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.End.Adjoin
public import TauCeti.LinearAlgebra.End.Idempotent
public import TauCeti.LinearAlgebra.End.TensorProduct
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Isomorphisms
public import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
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
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.Submodule.Pi.Coordinate
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.LinearAlgebra.TensorProduct.Cyclic
public import TauCeti.LinearAlgebra.TensorProduct.Intersection
public import TauCeti.LinearAlgebra.Trace.Basic
public import TauCeti.LinearAlgebra.Unimodular
public import TauCeti.Logic.Equiv.Basic
public import TauCeti.Order.CompactlyGenerated
public import TauCeti.Order.CompleteBooleanAlgebra
public import TauCeti.Order.SupIndep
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
public import TauCeti.RingTheory.Artinian.Finite
public import TauCeti.RingTheory.Derivation.Basic
public import TauCeti.RingTheory.Derivation.Ideal
public import TauCeti.RingTheory.Derivation.IntermediateField
public import TauCeti.RingTheory.Etale.Field
public import TauCeti.RingTheory.FiniteType.AlgHom
public import TauCeti.RingTheory.FiniteType.ULift
public import TauCeti.RingTheory.Flat.Colinear
public import TauCeti.RingTheory.Flat.Descent
public import TauCeti.RingTheory.Flat.FractionRing
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.Flat.TensorProduct
public import TauCeti.RingTheory.Flat.TorsionFree
public import TauCeti.RingTheory.Flat.Tower
public import TauCeti.RingTheory.Ideal.Colon
public import TauCeti.RingTheory.Ideal.Extended
public import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.Ideal.Quotient.Nilpotent
public import TauCeti.RingTheory.Ideal.Span.Pair
public import TauCeti.RingTheory.Idempotents.Combination
public import TauCeti.RingTheory.Idempotents.Connected.Geometric
public import TauCeti.RingTheory.Idempotents.Connected.ScalarExtension
public import TauCeti.RingTheory.Idempotents.LinearIndependent
public import TauCeti.RingTheory.Idempotents.Primitive.Central
public import TauCeti.RingTheory.Kaehler.Separable
public import TauCeti.RingTheory.Localization.Annihilator
public import TauCeti.RingTheory.Localization.Module.TensorProduct
public import TauCeti.RingTheory.Localization.Pi
public import TauCeti.RingTheory.Localization.TensorProduct
public import TauCeti.RingTheory.Localization.Tower
public import TauCeti.RingTheory.QuasiFinite.Basic
public import TauCeti.RingTheory.Regular.IsSMulRegular
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.RingHom.Quotient
public import TauCeti.RingTheory.RingHom.SquareZero
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer
public import TauCeti.RingTheory.Semisimple.Schur
public import TauCeti.RingTheory.SimpleModule.Endomorphism
public import TauCeti.RingTheory.Spectrum.Prime.Finite
public import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import TauCeti.RingTheory.TensorProduct.IsIntegral
public import TauCeti.RingTheory.TensorProduct.LiftEquiv
public import TauCeti.RingTheory.TotallySplit
public import TauCeti.RingTheory.Unramified.Fiber
public import TauCeti.SetTheory.Cardinal.Finite
public import TauCeti.Topology.Compactness.Compact
public import TauCeti.Topology.Connected.Basic
public import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.Maps.IsInducing
public import TauCeti.Topology.Separation.InvFunOn
public import TauCeti.Topology.Sheaves.Presheaf
public import TauCeti.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.Topology.Sober

/-!
# Character Differential

Differentials of characters on a diagonalizable group. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K M : Type*} [Field K] [CommGroup M]

/-- The differential of a character, evaluated on the tangent space
of the diagonalizable group with coordinate algebra `K[M]`. -/
def characterDifferential (α : M) :
    Derivation K (MonoidAlgebra K M)
      (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K M) K) →ₗ[K] K where
  toFun h := TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K (MonoidAlgebra K M) K
    (h (MonoidAlgebra.single α 1))
  map_add' h k := by simp only [add_apply, map_add]
  map_smul' c h := by
    exact TauCeti.algEquivSelf_derivation_smul_apply c h _

/-- The equality is

```lean
characterDifferential (K := K) α h =
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K (MonoidAlgebra K M) K
        (h (MonoidAlgebra.single α 1))
```
-/
@[simp] theorem characterDifferential_apply (α : M)
    (h : Derivation K (MonoidAlgebra K M)
      (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K M) K)) :
    characterDifferential (K := K) α h =
      TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K (MonoidAlgebra K M) K
        (h (MonoidAlgebra.single α 1)) := rfl

/-- The equality is

```lean
characterDifferential (K := K) (1 : M) = 0
```
-/
@[simp] theorem characterDifferential_one :
    characterDifferential (K := K) (1 : M) = 0 := by
  ext h
  change TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K (MonoidAlgebra K M) K
    (h (MonoidAlgebra.single 1 1)) = 0
  rw [← MonoidAlgebra.one_def, Derivation.map_one_eq_zero, map_zero]

/-- Multiplication of characters differentiates to addition of functionals. -/
theorem characterDifferential_mul (α β : M) :
    characterDifferential (K := K) (α * β) =
      characterDifferential α + characterDifferential β := by
  ext h
  simp only [LinearMap.add_apply, characterDifferential_apply]
  rw [show MonoidAlgebra.single (α * β) (1 : K) =
    MonoidAlgebra.single α 1 * MonoidAlgebra.single β 1 by
      rw [MonoidAlgebra.single_mul_single, one_mul]]
  rw [Derivation.leibniz, map_add,
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul,
    TauCeti.Bialgebra.CounitAlgebra.algEquivSelf_smul]
  simp only [MonoidAlgebra.counit_single, Bialgebra.counit_one, map_one, one_mul]
  exact add_comm _ _

/-- The equality is

```lean
characterDifferential (K := K) α⁻¹ = -characterDifferential α
```
-/
@[simp] theorem characterDifferential_inv (α : M) :
    characterDifferential (K := K) α⁻¹ = -characterDifferential α := by
  have h := characterDifferential_mul (K := K) α⁻¹ α
  rw [inv_mul_cancel, characterDifferential_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The tangent Lie algebra of a diagonalizable group is abelian, using its
convolution bracket. -/
theorem diagonalizableTangent_lie_eq_zero
    (h d : Derivation K (MonoidAlgebra K M)
      (TauCeti.Bialgebra.CounitAlgebra K (MonoidAlgebra K M) K)) :
    ⁅h, d⁆ = 0 := by
  ext a
  have hbr := DFunLike.congr_fun (Derivation.coe_bracket h d) a
  have hcomm : WithConv.toConv h.toLinearMap * WithConv.toConv d.toLinearMap =
      WithConv.toConv d.toLinearMap * WithConv.toConv h.toLinearMap := mul_comm _ _
  rw [hcomm, sub_self] at hbr
  exact hbr

end ReductiveGroups
