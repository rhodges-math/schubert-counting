module

public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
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
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Algebra.Star.Pi
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.Associated
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Determinant
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.Basis
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.MoveAdd
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology
public import TauCeti.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Congruence.Ring
public import TauCeti.RingTheory.Ideal.GoingDown
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.Ideal.LiesOver
public import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
public import TauCeti.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.LocalRing.Quotient
public import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.KrullDimension.ClosedCover

/-! # Closed-point fibre dimension inequalities

Maximal ideals of an integral finite-type algebra over a field have height equal to
the dimension of the algebra. Noether normalization and going down reduce this to the
polynomial-ring height recursion. The height inequality for a fibre then bounds the
source dimension at every maximal ideal.

## Main results

* `GroupActions.height_eq_dim_of_finiteType`: maximal ideals have full height.
* `GroupActions.ringKrullDim_le_add_fiber`: dimension is bounded by base plus fibre.
-/

@[expose] public section

open MvPolynomial

namespace GroupActions

universe u v

variable {K : Type u} [Field K]

private theorem heightMvPolynomial {ι : Type v} [Finite ι] (P : Ideal (MvPolynomial ι K))
    [P.IsMaximal] :
    (P.height : WithBot ℕ∞) = Nat.card ι := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let Q := P.comap (RingHomClass.toRingHom (renameEquiv K e).toRingEquiv)
    have : Q.IsMaximal := Ideal.comap_isMaximal_of_equiv _
    calc
      _ = (Q.height : WithBot ℕ∞) := by rw [RingEquiv.height_comap]
      _ = Nat.card _ := ih Q
      _ = _ := by rw [Nat.card_congr e]
  | h_empty =>
    simp only [Nat.card_eq_fintype_card, Fintype.card_pempty, Nat.cast_zero]
    apply le_antisymm
    · simp
    · exact WithBot.coe_le_coe.mpr bot_le
  | @h_option ι _ ih =>
    let e := optionEquivLeft K ι
    let Q := P.comap (RingHomClass.toRingHom e.symm.toRingEquiv)
    have : Q.IsMaximal := Ideal.comap_isMaximal_of_equiv _
    let p := Q.under (MvPolynomial ι K)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    rw [← e.symm.toRingEquiv.height_comap P,
      Polynomial.height_eq_height_add_one p Q, WithBot.coe_add, WithBot.coe_one, ih p]
    simp

/-- A maximal ideal of an integral finite-type algebra over a field has full height. -/
theorem height_eq_dim_of_finiteType (A : Type*) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (P : Ideal A) [P.IsMaximal] :
    (P.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let R := MvPolynomial (Fin n) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsDomain R := inferInstance
  have : UniqueFactorizationMonoid R := inferInstance
  have : IsIntegrallyClosed R := inferInstance
  have : Algebra.HasGoingDown R A := inferInstance
  let p := P.under R
  have : p.IsMaximal := inferInstance
  have hp : (p.height : WithBot ℕ∞) = ringKrullDim A := by
    rw [heightMvPolynomial (K := K) (ι := Fin n) p,
      TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hinj hint,
      Nat.card_fin]
  apply le_antisymm Ideal.height_le_ringKrullDim_of_isPrime
  rw [← hp]
  apply WithBot.coe_le_coe.mpr
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
  exact le_add_of_nonneg_right bot_le

/-- The fibre under a maximal source ideal bounds the source dimension from below. -/
theorem ringKrullDim_le_add_fiber (R : Type*) (A : Type*)
    [CommRing R] [CommRing A] [Algebra K R] [Algebra K A]
    [Algebra.FiniteType K R] [Algebra.FiniteType K A] [IsDomain A] [Algebra R A]
    (P : Ideal A) [P.IsMaximal] :
    ringKrullDim A ≤ ringKrullDim R + ringKrullDim ((P.under R).Fiber A) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  rw [← height_eq_dim_of_finiteType (K := K) A P]
  refine (Ideal.height_le_height_add_ringKrullDim_fiber (P.under R) P).trans ?_
  gcongr
  exact Ideal.height_le_ringKrullDim_of_isPrime

end GroupActions
