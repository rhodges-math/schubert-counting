module

public import Mathlib.RingTheory.Grassmannian
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Localization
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
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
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
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-!
# Finite projective quotients from principal-local frames

Let `s : I → A` generate the unit ideal. Isomorphisms from the
localizations `A[s i⁻¹] ⊗[A] M` to the rank-`d` free modules imply that
`M` is finitely presented, flat, projective, and has stalk rank `d`.
Finite presentation and flatness descend along the tensor
localization maps; projectivity follows from these two derived properties.
For a prime of `A`, a member of the principal cover lifts it to a prime
of the corresponding localization, where the given frame computes rank.

Specializing to `M = (Fin n → A) / K` gives a Mathlib
`Module.Grassmannian` whose submodule is definitionally `K`. No global
basis, nontrivial-ring hypothesis, nonempty index type, or rank restriction
is assumed. In particular zero rings and rank zero are retained.

The local frames are intermediate geometric data; they are produced
from an incoming Grassmannian-chart morphism in
`Schemes/SelectedMorphismQuotient.lean`.
Finite projectivity and stalk rank are conclusions here, not input fields.
-/

@[expose] public section

noncomputable section

namespace FlagVarieties.Foundations.LocalQuotientProjectivity

open TensorProduct

variable {A : Type*} [CommRing A] {I : Type*}
  (M : Type*) [AddCommGroup M] [Module A M] {d : ℕ}
  (s : I → A) (hs : Ideal.span (Set.range s) = ⊤)
  (frame : ∀ i, Localization.Away (s i) ⊗[A] M ≃ₗ[Localization.Away (s i)]
    (Fin d → Localization.Away (s i)))

include hs frame

/-- Finite presentation is derived from the principal-local tensor frames. -/
theorem finitePresentation_of_principal_frames : Module.FinitePresentation A M := by
  apply Module.FinitePresentation.of_localizationSpan' (Set.range s) hs
    (Rₚ := fun g : Set.range s => Localization.Away g.val)
    (fun g : Set.range s => TensorProduct.mk A (Localization.Away g.val) M 1)
  rintro ⟨g, i, rfl⟩
  let := Module.Finite.equiv (frame i).symm
  let := Module.Projective.of_equiv (frame i).symm
  exact Module.finitePresentation_of_projective _ _

/-- The same localization maps descend flatness. -/
theorem flat_of_principal_frames : Module.Flat A M := by
  apply Module.flat_of_isLocalized_span (R := A) A M (Set.range s) hs
    (fun g : Set.range s => Localization.Away g.val ⊗[A] M)
    (fun g : Set.range s => TensorProduct.mk A (Localization.Away g.val) M 1)
  rintro ⟨g, i, rfl⟩
  let := IsLocalization.flat (Localization.Away (s i)) (Submonoid.powers (s i))
  let := Module.Projective.of_equiv (frame i).symm
  exact Module.Flat.trans A (Localization.Away (s i)) _

/-- Projectivity is a consequence of the descended finite presentation and flatness. -/
theorem projective_of_principal_frames : Module.Projective A M := by
  let := finitePresentation_of_principal_frames M s hs frame
  let := flat_of_principal_frames M s hs frame
  exact Module.Flat.projective_of_finitePresentation

/-- Finite free frames on a principal cover imply finite generation of the module. -/
theorem finite_of_principal_frames : Module.Finite A M := by
  let := finitePresentation_of_principal_frames M s hs frame
  infer_instance

/-- Stalk rank is computed on a principal neighborhood of each prime.
Only the existence of that prime supplies the local nontriviality instance. -/
theorem rankAtStalk_of_principal_frames (p : PrimeSpectrum A) :
    Module.rankAtStalk M p = d := by
  have hcover : (⨆ i, PrimeSpectrum.basicOpen (s i)) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr hs
  have hp : p ∈ ⨆ i, PrimeSpectrum.basicOpen (s i) := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  obtain ⟨p', hp'⟩ : p ∈ Set.range
      (PrimeSpectrum.comap (algebraMap A (Localization.Away (s i)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (s i)) (s i)]
    exact hi
  let := finite_of_principal_frames M s hs frame
  let := projective_of_principal_frames M s hs frame
  let : Nontrivial (Localization.Away (s i)) := p'.nontrivial
  rw [← hp', ← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_of_equiv (frame i),
    Module.rankAtStalk_pi (fun _ : Fin d => Localization.Away (s i)) p']
  simp [finsum_eq_sum_of_fintype]


end FlagVarieties.Foundations.LocalQuotientProjectivity

namespace FlagVarieties.Foundations

open TensorProduct

variable {A : Type*} [CommRing A] {I : Type*} {n d : ℕ}
  (K : Submodule A (Fin n → A)) (s : I → A) (hs : Ideal.span (Set.range s) = ⊤)
  (frame : ∀ i, Localization.Away (s i) ⊗[A] ((Fin n → A) ⧸ K) ≃ₗ[Localization.Away (s i)]
    (Fin d → Localization.Away (s i)))

/-- Local quotient frames produce a Grassmannian point with
exactly the specified global submodule, not merely an isomorphic quotient. -/
def grassmannianOfPrincipalQuotientFrames : Module.Grassmannian A (Fin n → A) d where
  toSubmodule := K
  finite_quotient := LocalQuotientProjectivity.finite_of_principal_frames _ s hs frame
  projective_quotient := LocalQuotientProjectivity.projective_of_principal_frames _ s hs frame
  rankAtStalk_eq := LocalQuotientProjectivity.rankAtStalk_of_principal_frames _ s hs frame


end FlagVarieties.Foundations

