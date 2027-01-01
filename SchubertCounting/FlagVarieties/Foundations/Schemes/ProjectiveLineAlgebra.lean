module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Fin.VecNotation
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
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Algebra of ordered projective coordinates

The standard grading and the evaluation map used by the `Proj`
construction. A unimodular pair makes the mapped irrelevant ideal the
unit ideal, without requiring either coordinate individually to be a unit.
-/

@[expose] public section

noncomputable section

namespace FlagVarieties.Foundations.ProjectiveLine

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard total-degree grading on two ordered variables. -/
abbrev grading : ℕ → Submodule R (MvPolynomial (Fin 2) R) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R

/-- Each projective-line coordinate variable belongs to the irrelevant ideal. -/
theorem variable_mem_irrelevant (i : Fin 2) :
    MvPolynomial.X i ∈ (HomogeneousIdeal.irrelevant (grading R)).toIdeal :=
  HomogeneousIdeal.mem_irrelevant_of_mem (grading R) (by decide : 0 < (1 : ℕ))
    (MvPolynomial.isHomogeneous_X R i)

/-- The constants as elements of the degree-zero part. -/
def constants : R →+* grading R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin 2) r⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' r s := Subtype.ext (map_mul MvPolynomial.C r s)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' r s := Subtype.ext (map_add MvPolynomial.C r s)


variable {R} {S : Type*} [CommRing S] (φ : R →+* S) (δ ε : S)

/-- Evaluation at the ordered quotient-coordinate pair. -/
def evaluation : MvPolynomial (Fin 2) R →+* S :=
  MvPolynomial.eval₂Hom φ ![δ, ε]

/-- Projective-line evaluation sends each variable to its corresponding section. -/
@[simp] theorem evaluation_X (i : Fin 2) :
    evaluation φ δ ε (MvPolynomial.X i) = ![δ, ε] i :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- Projective-line evaluation sends constants through the base ring map. -/
@[simp] theorem evaluation_C (r : R) :
    evaluation φ δ ε (MvPolynomial.C r) = φ r :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- Bézout coefficients put one in the image of the irrelevant ideal. -/
theorem map_irrelevant_eq_top (h : IsCoprime δ ε) :
    (HomogeneousIdeal.irrelevant (grading R)).toIdeal.map (evaluation φ δ ε) = ⊤ := by
  let I := (HomogeneousIdeal.irrelevant (grading R)).toIdeal.map (evaluation φ δ ε)
  have hδ : δ ∈ I := by
    simpa only [evaluation_X, Matrix.cons_val_zero] using
      Ideal.mem_map_of_mem (evaluation φ δ ε) (variable_mem_irrelevant R 0)
  have hε : ε ∈ I := by
    simpa only [evaluation_X, Matrix.cons_val_one, Matrix.cons_val_zero] using
      Ideal.mem_map_of_mem (evaluation φ δ ε) (variable_mem_irrelevant R 1)
  obtain ⟨a, b, hab⟩ := h
  apply (Ideal.eq_top_iff_one _).mpr
  change (1 : S) ∈ I
  rw [← hab]
  exact I.add_mem (I.mul_mem_left a hδ) (I.mul_mem_left b hε)

end FlagVarieties.Foundations.ProjectiveLine
