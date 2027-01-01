module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Tactic.Ring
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-! # The affine cotangent bundle and the canonical one-form -/

@[expose] public section

open KaehlerDifferential

namespace Counting

noncomputable section

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The affine cotangent bundle has the symmetric algebra of the tangent
module as its coordinate ring. -/
abbrev AffineCotangentRing :=
  SymmetricAlgebra A (Module.Dual A Ω[A⁄k])

variable {k A} {L ι κ : Type*} [CommRing L] [Algebra A L]

/-- A basis of differentials trivializes the affine cotangent bundle. -/
def affineCotangentChart [Fintype ι] (b : Module.Basis ι A Ω[A⁄k]) :
    AffineCotangentRing k A ≃ₐ[A] MvPolynomial ι A := by
  classical
  exact SymmetricAlgebra.equivMvPolynomial b.dualBasis

/-- Values of the cotangent coordinates evaluate the dual basis of the
differentials. This map is the functor of points of the affine cotangent bundle. -/
def affineCotangentPoint (p : AffineCotangentRing k A →ₐ[A] L) :
    Module.Dual A Ω[A⁄k] →ₗ[A] L :=
  p.toLinearMap.comp (SymmetricAlgebra.ι A _)

/-- The canonical one-form pairs the cotangent vector with the projected tangent
vector. A basis computes the pairing by the sum of the matching coordinates. -/
def affineCotangentForm [Fintype ι] (b : Module.Basis ι A Ω[A⁄k])
    (p : AffineCotangentRing k A →ₐ[A] L) (d : Ω[A⁄k] →ₗ[A] L) : L := by
  classical
  exact ∑ i, affineCotangentPoint p (b.dualBasis i) * d (b i)

variable [Algebra k L] [IsScalarTower k A L]

/-- In coordinates given by exact differentials, the canonical form is
`∑ ξᵢ dxᵢ`. -/
theorem affineCotangentForm_exact_coordinates [Fintype ι] (b : Module.Basis ι A Ω[A⁄k])
    (x : ι → A) (hb : ∀ i, b i = D k A (x i))
    (p : MvPolynomial ι A →ₐ[A] L) (d : Derivation k A L) :
    affineCotangentForm b (p.comp (affineCotangentChart b).toAlgHom) d.liftKaehlerDifferential =
      ∑ i, p (MvPolynomial.X i) * d (x i) := by
  classical
  unfold affineCotangentForm
  apply Finset.sum_congr rfl
  intro i _
  have hxi : affineCotangentPoint (p.comp (affineCotangentChart b).toAlgHom) (b.dualBasis i) =
      p (MvPolynomial.X i) := by
    change p (affineCotangentChart b (SymmetricAlgebra.ι A _ (b.dualBasis i))) = _
    rw [affineCotangentChart, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  rw [hxi, hb, Derivation.liftKaehlerDifferential_comp_D]

end

end Counting
