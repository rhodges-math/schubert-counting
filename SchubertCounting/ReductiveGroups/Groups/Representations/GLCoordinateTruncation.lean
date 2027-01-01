module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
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
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar
public import TauCeti.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.Algebra.Star.Basic
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import all TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra

/-!
# GL Coordinate Truncation

Finite-dimensional numerator-degree pieces of the coordinate Hopf algebra of GL. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K : Type*} [Field K] (n : ℕ)

/-- Polynomials in the entries of an `n × n` matrix. -/
abbrev MatrixPolynomial := MvPolynomial (Fin n × Fin n) K

/-- Matrix-entry polynomials of total degree at most `d`. -/
def glPolynomialDegreeLE (d : ℕ) : Submodule K (MatrixPolynomial (K := K) n) where
  carrier := {p | p.totalDegree ≤ d}
  zero_mem' := by simp [MvPolynomial.totalDegree_zero]
  add_mem' := by
    intro p q hp hq
    exact (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)
  smul_mem' := by
    intro c p hp
    exact (MvPolynomial.totalDegree_smul_le c p).trans hp

private theorem glPolynomialDegreeLE_eq_span (d : ℕ) :
    glPolynomialDegreeLE (K := K) n d =
      Submodule.span K {p : MatrixPolynomial (K := K) n |
        ∃ m : (Fin n × Fin n) →₀ ℕ,
          m.degree ≤ d ∧ p = MvPolynomial.monomial m 1} := by
  apply le_antisymm
  · intro p hp
    rw [MvPolynomial.as_sum p]
    apply Submodule.sum_mem
    intro m hm
    have hmdeg : m.degree ≤ d :=
      (MvPolynomial.le_totalDegree hm).trans hp
    have hmono : (MvPolynomial.monomial m (1 : K)) ∈
        Submodule.span K {q : MatrixPolynomial (K := K) n |
          ∃ m : (Fin n × Fin n) →₀ ℕ,
            m.degree ≤ d ∧ q = MvPolynomial.monomial m 1} :=
      Submodule.subset_span ⟨m, hmdeg, rfl⟩
    simpa [MvPolynomial.smul_monomial] using
      (Submodule.smul_mem _ (p.coeff m) hmono)
  · apply Submodule.span_le.mpr
    rintro p ⟨m, hm, rfl⟩
    change (MvPolynomial.monomial m (1 : K)).totalDegree ≤ d
    simpa [MvPolynomial.totalDegree_monomial, Finsupp.degree_apply, Finsupp.sum] using hm

/-- Every polynomial total-degree piece is finite-dimensional over the field. -/
theorem glPolynomialDegreeLE_finite (d : ℕ) :
    Module.Finite K (glPolynomialDegreeLE (K := K) n d) := by
  rw [glPolynomialDegreeLE_eq_span]
  apply Module.Finite.span_of_finite K
  have hfinite : ({m : (Fin n × Fin n) →₀ ℕ | m.degree ≤ d} : Set _).Finite :=
    Finsupp.finite_of_degree_le d
  simpa [Set.image, eq_comm] using
    hfinite.image (fun m => MvPolynomial.monomial m (1 : K))

/-- The determinant of the generic `n × n` matrix, as a polynomial in the matrix entries. -/
abbrev determinantPolynomial : MatrixPolynomial (K := K) n :=
  Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) K)

/-- The inverse of the generic determinant in the coordinate ring of `GLₙ`. -/
abbrev determinantInverse : TauCeti.GeneralLinear.CoordinateRing K n :=
  IsLocalization.Away.invSelf (determinantPolynomial (K := K) n)

/-- The numerator-degree `d`, denominator-power `r` piece, inside the coordinate Hopf
algebra. The image construction does not assume that localization is injective. -/
def glCoordinateTruncation (r d : ℕ) :
    Submodule K (TauCeti.GeneralLinear.coordinateHopfAlgebra K n) :=
  LinearMap.range <|
    (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K n).toLinearEquiv.toLinearMap |>.comp
      ((LinearMap.mulRight K ((determinantInverse (K := K) n) ^ r)).comp
        ((TauCeti.GeneralLinear.coordinateRingMap K n).toLinearMap.comp
          (glPolynomialDegreeLE (K := K) n d).subtype))

/-- Each numerator-degree and denominator-power piece is finite-dimensional. -/
theorem glCoordinateTruncation_finite (r d : ℕ) :
    Module.Finite K (glCoordinateTruncation (K := K) n r d) := by
  unfold glCoordinateTruncation
  let f :=
    (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K n).toLinearEquiv.toLinearMap |>.comp
      ((LinearMap.mulRight K ((determinantInverse (K := K) n) ^ r)).comp
        ((TauCeti.GeneralLinear.coordinateRingMap K n).toLinearMap.comp
          (glPolynomialDegreeLE (K := K) n d).subtype))
  change Module.Finite K f.range
  have : Module.Finite K (glPolynomialDegreeLE (K := K) n d) :=
    glPolynomialDegreeLE_finite n d
  apply Module.Finite.of_surjective f.rangeRestrict
  rintro ⟨x, ⟨a, ha⟩⟩
  exact ⟨a, Subtype.ext ha⟩

/-- The finite-dimensional pieces exhaust every coordinate of the `GLₙ` Hopf algebra. -/
theorem glCoordinateTruncation_exhaustive
    (b : TauCeti.GeneralLinear.coordinateHopfAlgebra K n) :
    ∃ r d : ℕ, b ∈ glCoordinateTruncation (K := K) n r d := by
  let z : TauCeti.GeneralLinear.CoordinateRing K n :=
    (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K n).symm b
  let a := (IsLocalization.Away.sec (determinantPolynomial (K := K) n) z).1
  let r := (IsLocalization.Away.sec (determinantPolynomial (K := K) n) z).2
  let d := a.totalDegree
  refine ⟨r, d, ?_⟩
  have ha : a ∈ glPolynomialDegreeLE (K := K) n d := by
    change a.totalDegree ≤ d
    rfl
  let p : glPolynomialDegreeLE (K := K) n d := ⟨a, ha⟩
  have hunit : TauCeti.GeneralLinear.coordinateRingMap K n
      (determinantPolynomial (K := K) n) * determinantInverse (K := K) n = 1 := by
    exact IsLocalization.Away.mul_invSelf _
  have hpow : TauCeti.GeneralLinear.coordinateRingMap K n
      ((determinantPolynomial (K := K) n) ^ r) *
        (determinantInverse (K := K) n) ^ r = 1 := by
    rw [map_pow, ← mul_pow, hunit, one_pow]
  have hz : z = TauCeti.GeneralLinear.coordinateRingMap K n a *
      (determinantInverse (K := K) n) ^ r := by
    calc
      z = z * 1 := (mul_one z).symm
      _ = z * (TauCeti.GeneralLinear.coordinateRingMap K n
        ((determinantPolynomial (K := K) n) ^ r) *
          (determinantInverse (K := K) n) ^ r) := by rw [hpow]
      _ = (z * TauCeti.GeneralLinear.coordinateRingMap K n
        ((determinantPolynomial (K := K) n) ^ r)) *
          (determinantInverse (K := K) n) ^ r := by ring
      _ = TauCeti.GeneralLinear.coordinateRingMap K n a *
          (determinantInverse (K := K) n) ^ r := by
            rw [TauCeti.GeneralLinear.coordinateRingMap_apply]
            rw [IsLocalization.Away.sec_spec (determinantPolynomial (K := K) n) z]
            rfl
  change ∃ p : glPolynomialDegreeLE (K := K) n d,
    ((TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K n).toLinearEquiv.toLinearMap).comp
        ((LinearMap.mulRight K ((determinantInverse (K := K) n) ^ r)).comp
          ((TauCeti.GeneralLinear.coordinateRingMap K n).toLinearMap.comp
            (glPolynomialDegreeLE (K := K) n d).subtype)) p = b
  refine ⟨p, ?_⟩
  change TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K n
    (TauCeti.GeneralLinear.coordinateRingMap K n a *
      (determinantInverse (K := K) n) ^ r) = b
  rw [← hz]
  exact (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K n).apply_symm_apply b

end ReductiveGroups
