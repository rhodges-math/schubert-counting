module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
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
public import Mathlib.Algebra.Category.Ring.LinearAlgebra
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.Discrete.StructuredArrow
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Bicones
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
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
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace.ResidueField
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.Spectrum.Prime.TensorProduct
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.WithTopology

/-!
# Separatedness detected by finitely many morphisms

A finite family of maps into separated schemes factors through a separated
scheme (their iterated binary product). If that family detects equality of
all scheme morphisms, the factor map is a monomorphism, so its source is
separated. No reducedness or condition only on field-valued points suffices
or is used here.
-/

@[expose] public section

noncomputable section

namespace FlagVarieties.Foundations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

/-- The product of two separated schemes is separated. -/
theorem separated_binaryProduct (X Y : Scheme.{u})
    [X.IsSeparated] [Y.IsSeparated] : (X ⨯ Y).IsSeparated := by
  have : IsSeparated (prod.snd : X ⨯ Y ⟶ Y) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' X Y)
      (inferInstance : IsSeparated (terminal.from X))
  constructor
  rw [← terminal.comp_from (prod.snd : X ⨯ Y ⟶ Y)]
  infer_instance

/-- A finite family of maps to separated schemes factors through a separated scheme. -/
theorem finiteFamily_factors_through_separated {X : Scheme.{u}} {n : ℕ}
    (Y : Fin n → Scheme.{u}) [∀ i, (Y i).IsSeparated]
    (f : ∀ i, X ⟶ Y i) :
    ∃ (Z : Scheme.{u}) (g : X ⟶ Z), Z.IsSeparated ∧
      ∀ i, ∃ p : Z ⟶ Y i, g ≫ p = f i := by
  induction n with
  | zero =>
    exact ⟨⊤_ Scheme, terminal.from X, ⟨inferInstance⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨Z, g, hZ, hp⟩ := ih (fun i => Y i.succ) (fun i => f i.succ)
    let := hZ
    refine ⟨Y 0 ⨯ Z, prod.lift (f 0) g, separated_binaryProduct (Y 0) Z, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨prod.fst, by simp⟩
    · obtain ⟨p, h⟩ := hp j
      exact ⟨prod.snd ≫ p, by simpa using h⟩

/-- Detection on all sources, including nonreduced schemes, implies separatedness. -/
theorem separated_of_finite_jointly_mono {X : Scheme.{u}} {n : ℕ}
    (Y : Fin n → Scheme.{u}) [∀ i, (Y i).IsSeparated]
    (f : ∀ i, X ⟶ Y i)
    (h : ∀ (T : Scheme.{u}) (a b : T ⟶ X),
      (∀ i, a ≫ f i = b ≫ f i) → a = b) : X.IsSeparated := by
  obtain ⟨Z, g, hZ, hp⟩ := finiteFamily_factors_through_separated Y f
  let := hZ
  have : Mono g := ⟨by
    intro T a b hab
    apply h T a b
    intro i
    obtain ⟨p, hi⟩ := hp i
    rw [← hi]
    simpa only [← Category.assoc] using congrArg (fun k => k ≫ p) hab⟩
  constructor
  rw [← terminal.comp_from g]
  infer_instance

end FlagVarieties.Foundations
