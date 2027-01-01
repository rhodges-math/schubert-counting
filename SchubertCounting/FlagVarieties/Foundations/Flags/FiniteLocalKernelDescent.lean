module

public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.Data.Finset.Lattice.Fold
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
public import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Descent of finitely many compatible localized submodules

A finite family of local kernels descends by intersecting its inverse
images. The compatibility required here is the explicit denominator-clearing
condition; applications must derive it from their overlap equations.
No finite generation of the kernels or reducedness of the rings is needed.
-/

@[expose] public section

namespace FlagVarieties.Foundations.QuotientCharts

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Clearing a power of the inverted element suffices for inclusion after localization. -/
theorem localized_submodule_le_of_pow_smul_mem
    (a : A) (B : Type*) [CommRing B] [Algebra A B] [IsLocalization.Away a B]
    {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (f : M →ₗ[A] N) [IsLocalizedModule.Away a f]
    (P Q : Submodule A M)
    (h : ∀ m ∈ P, ∃ k : ℕ, a ^ k • m ∈ Q) :
    P.localized' B (.powers a) f ≤ Q.localized' B (.powers a) f := by
  rw [Submodule.localized'_eq_span, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨k, hk⟩ := h m hm
  refine ⟨a ^ k • m, hk, ⟨a ^ k, ⟨k, rfl⟩⟩, ?_⟩
  exact IsLocalizedModule.mk'_cancel (S := .powers a) f m ⟨a ^ k, ⟨k, rfl⟩⟩

/-- Localization preserves the finite intersection used in kernel descent. -/
theorem localized_submodule_iInf_finite
    (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]
    {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (f : M →ₗ[A] N) [IsLocalizedModule S f]
    {I : Type*} [Fintype I] (P : I → Submodule A M) :
    (⨅ i, P i).localized' B S f = ⨅ i, (P i).localized' B S f := by
  classical
  simpa only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_true, Function.comp_apply,
    Submodule.IsLocalizedModule.localized'FrameHom_apply] using
    map_finset_inf (Submodule.localized'FrameHom B S f) Finset.univ P

/-- The intersection of inverse images has precisely the prescribed local kernels.
The explicit power condition is derived from overlap compatibility in
`Schemes/SelectedMorphismKernelDescent.lean`. -/
theorem finite_local_kernels_descend
    {I : Type*} [Fintype I] (s : I → A)
    (B : I → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    [∀ i, IsLocalization.Away (s i) (B i)]
    (N : I → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
    [∀ i, Module (B i) (N i)] [∀ i, IsScalarTower A (B i) (N i)]
    (f : ∀ i, M →ₗ[A] N i) [∀ i, IsLocalizedModule.Away (s i) (f i)]
    (P : ∀ i, Submodule (B i) (N i))
    (h : ∀ i j m, f i m ∈ P i → ∃ k : ℕ, f j (s i ^ k • m) ∈ P j)
    (i : I) :
    (⨅ j, ((P j).restrictScalars A).comap (f j)).localized' (B i) (.powers (s i)) (f i) =
      P i := by
  let Q (j : I) : Submodule A M := ((P j).restrictScalars A).comap (f j)
  have hself : (Q i).localized' (B i) (.powers (s i)) (f i) = P i :=
    (Submodule.localized'gi (B i) (.powers (s i)) (f i)).l_u_eq (P i)
  change (⨅ j, Q j).localized' (B i) (.powers (s i)) (f i) = P i
  rw [localized_submodule_iInf_finite]
  apply le_antisymm
  · exact (iInf_le _ i).trans_eq hself
  · apply le_iInf
    intro j
    rw [← hself]
    exact localized_submodule_le_of_pow_smul_mem (s i) (B i) (f i) (Q i) (Q j)
      (fun m hm => h i j m hm)

end FlagVarieties.Foundations.QuotientCharts
