module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.Quotient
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
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Radical Quotient

The quotient of a finite-dimensional Lie algebra by its solvable radical
has trivial radical.  -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private def quotientLieHom (I : LieIdeal K L) : L →ₗ⁅K⁆ (L ⧸ I) where
  toLinearMap := (LieSubmodule.Quotient.mk' I).toLinearMap
  map_lie' := by intros; rfl

private theorem solvable_of_derived_le_solvable
    {I J : LieIdeal K L} [LieAlgebra.IsSolvable J]
    (m : ℕ) (h : LieAlgebra.derivedSeriesOfIdeal K L m I ≤ J) :
    LieAlgebra.IsSolvable I := by
  obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable K J
  have hj : LieAlgebra.derivedSeriesOfIdeal K L n J = ⊥ :=
    (LieIdeal.derivedSeries_eq_bot_iff J n).mp hn
  apply LieAlgebra.IsSolvable.mk (R := K) (L := I) (k := n + m)
  apply (LieIdeal.derivedSeries_eq_bot_iff I (n + m)).mpr
  rw [LieAlgebra.derivedSeriesOfIdeal_add]
  exact bot_unique ((LieAlgebra.derivedSeriesOfIdeal_mono h n).trans (le_of_eq hj))

/-- The solvable radical has a semisimple quotient in the precise sense of
trivial quotient radical. -/
theorem hasTrivialRadical_quotient_radical [Module.Finite K L] :
    LieAlgebra.HasTrivialRadical K (L ⧸ LieAlgebra.radical K L) := by
  let R := LieAlgebra.radical K L
  let q : L →ₗ⁅K⁆ (L ⧸ R) := quotientLieHom R
  apply LieAlgebra.hasTrivialRadical_of_no_solvable_ideals
  intro J hJ
  let P : LieIdeal K L := J.comap q
  have hP : ∀ m : ℕ,
      LieAlgebra.derivedSeriesOfIdeal K L m P ≤
        (LieAlgebra.derivedSeriesOfIdeal K (L ⧸ R) m J).comap q := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ m ih =>
      rw [show m + 1 = Nat.succ m from rfl]
      simp only [LieAlgebra.derivedSeriesOfIdeal_succ]
      exact (LieSubmodule.mono_lie ih ih).trans (LieIdeal.comap_bracket_le q)
  obtain ⟨m, hm⟩ := LieAlgebra.IsSolvable.solvable K J
  have hj : LieAlgebra.derivedSeriesOfIdeal K (L ⧸ R) m J = ⊥ :=
    (LieIdeal.derivedSeries_eq_bot_iff J m).mp hm
  have hPR : LieAlgebra.derivedSeriesOfIdeal K L m P ≤ R := by
    calc
      LieAlgebra.derivedSeriesOfIdeal K L m P ≤
          (LieAlgebra.derivedSeriesOfIdeal K (L ⧸ R) m J).comap q := hP m
      _ = q.ker := by rw [hj]; rfl
      _ = R := by
        ext x
        change (LieSubmodule.Quotient.mk' R x = 0) ↔ x ∈ R
        exact LieSubmodule.Quotient.mk_eq_zero (N := R) (m := x)
  have hsolv : LieAlgebra.IsSolvable P :=
    solvable_of_derived_le_solvable m hPR
  have hle : P ≤ R :=
    (LieAlgebra.LieIdeal.solvable_iff_le_radical (R := K) (L := L) P).mp hsolv
  have hJ : J = ⊥ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, rfl⟩ := (LieSubmodule.Quotient.surjective_mk' R) x
      have hy : y ∈ P := hx
      have hyr : y ∈ R := hle hy
      exact by simpa [q, quotientLieHom] using hyr
    · exact bot_le
  exact hJ

end ReductiveGroups
