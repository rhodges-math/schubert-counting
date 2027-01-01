module

public import Mathlib.Algebra.Lie.Solvable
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
# Radical Characteristic

The solvable radical and its bracket with the ambient Lie algebra are
characteristic ideals. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [IsNoetherian K L]

/-- A Lie automorphism preserves the solvable radical. -/
theorem radical_map_lieEquiv (e : L ≃ₗ⁅K⁆ L) :
    (LieAlgebra.radical K L).map e.toLieHom = LieAlgebra.radical K L := by
  let R := LieAlgebra.radical K L
  have hmap (n : ℕ) :
      LieAlgebra.derivedSeriesOfIdeal K L n (R.map e.toLieHom) =
        (LieAlgebra.derivedSeriesOfIdeal K L n R).map e.toLieHom := by
    induction n with
    | zero => simp [LieAlgebra.derivedSeriesOfIdeal_zero]
    | succ n ih =>
        rw [LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_succ, ih,
          LieIdeal.map_bracket_eq e.toLieHom e.surjective]
  have hsolv : LieAlgebra.IsSolvable (R.map e.toLieHom) := by
    obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable K R
    have hnil : LieAlgebra.derivedSeries K (R.map e.toLieHom) n = ⊥ := by
      rw [LieIdeal.derivedSeries_eq_bot_iff] at hn ⊢
      rw [hmap, hn]
      simp
    exact LieAlgebra.IsSolvable.mk hnil
  have hle : R.map e.toLieHom ≤ R :=
    le_sSup hsolv
  have hle' : R.map e.symm.toLieHom ≤ R := by
    let f := e.symm
    have hmap' (n : ℕ) :
        LieAlgebra.derivedSeriesOfIdeal K L n (R.map f.toLieHom) =
          (LieAlgebra.derivedSeriesOfIdeal K L n R).map f.toLieHom := by
      induction n with
      | zero => simp [LieAlgebra.derivedSeriesOfIdeal_zero]
      | succ n ih =>
          rw [LieAlgebra.derivedSeriesOfIdeal_succ,
            LieAlgebra.derivedSeriesOfIdeal_succ, ih,
            LieIdeal.map_bracket_eq f.toLieHom f.surjective]
    have hs : LieAlgebra.IsSolvable (R.map f.toLieHom) := by
      obtain ⟨n, hn⟩ := LieAlgebra.IsSolvable.solvable K R
      have hnil : LieAlgebra.derivedSeries K (R.map f.toLieHom) n = ⊥ := by
        rw [LieIdeal.derivedSeries_eq_bot_iff] at hn ⊢
        rw [hmap', hn]
        simp
      exact LieAlgebra.IsSolvable.mk hnil
    exact le_sSup hs
  apply le_antisymm hle
  intro x hx
  have h₁ := LieIdeal.mem_map (f := e.symm.toLieHom) hx
  have h₂ := hle' h₁
  have h₃ := LieIdeal.mem_map (f := e.toLieHom) h₂
  simpa using h₃

/-- The derived radical `[L, radical L]` is characteristic. -/
theorem bracket_radical_map_lieEquiv (e : L ≃ₗ⁅K⁆ L) :
    (⁅(⊤ : LieIdeal K L), LieAlgebra.radical K L⁆).map e.toLieHom =
      ⁅(⊤ : LieIdeal K L), LieAlgebra.radical K L⁆ := by
  rw [LieIdeal.map_bracket_eq e.toLieHom e.surjective]
  rw [radical_map_lieEquiv e]
  have htop : (⊤ : LieIdeal K L).map e.toLieHom = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    simp
  rw [htop]

end ReductiveGroups
