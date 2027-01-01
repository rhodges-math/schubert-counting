module

public import Mathlib.RingTheory.Localization.Integral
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
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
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
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # Clearing integrality denominators

Finitely many elements integral after localizing both the base ring and its algebra have a
common denominator whose multiples are integral in the original algebra. This is the
denominator-clearing step for spreading finite integral maps over an open part of a base.

## Main results

* `GroupActions.exists_common_integral_multiple`: one denominator clears all the integrality
  witnesses in a finite family.
* `GroupActions.integral_after_away`: inverting an integral multiple's scalar makes the
  original element integral over the localized base.
* `GroupActions.integral_localization_of_images`: integral images generate an integral
  localization when its denominators come from the localized base.
* `GroupActions.exists_integral_away`: an integral localization of a finite-type algebra
  spreads to an integral map after inverting one element of the base.
-/

@[expose] public section

namespace GroupActions

universe u v w z

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

private theorem integral_of_unit_smul {r : R} {x : A} (hr : IsUnit r)
    (hx : IsIntegral R (r • x)) : IsIntegral R x := by
  obtain ⟨u, rfl⟩ := hr
  have h := IsIntegral.smul ((u⁻¹ : Rˣ) : R) hx
  simpa only [smul_smul, Units.inv_mul, one_smul] using h

private theorem common_integral_multiple (M : Submonoid R) (t : Finset A)
    (h : ∀ x ∈ t, ∃ m : M, IsIntegral R ((m : R) • x)) :
    ∃ m : M, ∀ x ∈ t, IsIntegral R ((m : R) • x) := by
  classical
  revert h
  induction t using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, by simp only [Finset.notMem_empty, false_implies, implies_true]⟩
  | @insert x t _ ih =>
    intro h
    obtain ⟨a, ha⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨b, hb⟩ := ih (fun y hy ↦ h y (Finset.mem_insert_of_mem hy))
    refine ⟨a * b, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · change IsIntegral R (((a : R) * (b : R)) • y)
      rw [mul_comm, mul_smul]
      exact IsIntegral.smul (b : R) ha
    · change IsIntegral R (((a : R) * (b : R)) • y)
      rw [mul_smul]
      exact IsIntegral.smul (a : R) (hb y hy)

variable {Rₘ : Type w} {Aₘ : Type z} [CommRing Rₘ] [CommRing Aₘ]
  [Algebra R Rₘ] [Algebra A Aₘ] [Algebra R Aₘ] [Algebra Rₘ Aₘ]
  [IsScalarTower R A Aₘ] [IsScalarTower R Rₘ Aₘ]

private theorem integral_images_of_adjoin (t : Finset A)
    (ht : Algebra.adjoin R (t : Set A) = ⊤)
    (h : ∀ x ∈ t, IsIntegral Rₘ (algebraMap A Aₘ x)) :
    ∀ x : A, IsIntegral Rₘ (algebraMap A Aₘ x) := by
  let B : Subalgebra R A :=
    ((integralClosure Rₘ Aₘ).restrictScalars R).comap (IsScalarTower.toAlgHom R A Aₘ)
  have hb : Algebra.adjoin R (t : Set A) ≤ B := Algebra.adjoin_le fun x hx ↦ h x hx
  rw [ht] at hb
  exact fun x ↦ hb (show x ∈ (⊤ : Subalgebra R A) from trivial)

private theorem integral_multiple (M : Submonoid R) [IsLocalization M Rₘ]
    [IsLocalization (Algebra.algebraMapSubmonoid A M) Aₘ] {x : A}
    (hx : IsIntegral Rₘ (algebraMap A Aₘ x)) :
    ∃ m : M, IsIntegral R ((m : R) • x) := by
  obtain ⟨a, ha⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M _ hx
  have ha' : IsIntegral R (algebraMap A Aₘ ((a : R) • x)) := by
    simpa only [Submonoid.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply R A Aₘ] using ha
  obtain ⟨b, hb, hbx⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map M ha'
  refine ⟨⟨b, hb⟩ * a, ?_⟩
  change IsIntegral R ((b * (a : R)) • x)
  rw [mul_smul]
  exact hbx

/-- One denominator makes every member of a finite localized integral family integral. -/
theorem exists_common_integral_multiple (M : Submonoid R) [IsLocalization M Rₘ]
    [IsLocalization (Algebra.algebraMapSubmonoid A M) Aₘ] (t : Finset A)
    (h : ∀ x ∈ t, IsIntegral Rₘ (algebraMap A Aₘ x)) :
    ∃ m : M, ∀ x ∈ t, IsIntegral R ((m : R) • x) :=
  common_integral_multiple M t fun x hx ↦ integral_multiple M (h x hx)

/-- Inverting the scalar of an integral multiple makes the element integral over the new base. -/
theorem integral_after_away {r : R} [IsLocalization.Away r Rₘ] {x : A}
    (hx : IsIntegral R (r • x)) : IsIntegral Rₘ (algebraMap A Aₘ x) := by
  apply integral_of_unit_smul (IsLocalization.Away.algebraMap_isUnit (S := Rₘ) r)
  have hx' := IsIntegral.tower_top (A := Rₘ) (hx.algebraMap (B := Aₘ))
  simpa only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R A Aₘ,
    ← IsScalarTower.algebraMap_apply R Rₘ Aₘ] using hx'

/-- A localization is integral over the localized base if all original images are integral. -/
theorem integral_localization_of_images {r : R} [IsLocalization.Away r Rₘ]
    [IsLocalization.Away (algebraMap R A r) Aₘ]
    (h : ∀ x : A, IsIntegral Rₘ (algebraMap A Aₘ x)) : Algebra.IsIntegral Rₘ Aₘ := by
  constructor
  intro y
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (algebraMap R A r) y
  apply integral_of_unit_smul ((IsLocalization.Away.algebraMap_isUnit (S := Rₘ) r).pow n)
  have he : (algebraMap R Rₘ r) ^ n • y = algebraMap A Aₘ a := by
    simpa only [Algebra.smul_def, map_pow, ← IsScalarTower.algebraMap_apply R A Aₘ,
      ← IsScalarTower.algebraMap_apply R Rₘ Aₘ, mul_comm] using ha
  rw [he]
  exact h a

/-- Integrality of a localized finite-type algebra spreads after inverting one base element. -/
theorem exists_integral_away (M : Submonoid R) [Algebra.FiniteType R A]
    [IsLocalization M Rₘ] [IsLocalization (Algebra.algebraMapSubmonoid A M) Aₘ]
    [Algebra.IsIntegral Rₘ Aₘ] :
    ∃ m : M, (Localization.awayMap (algebraMap R A) (m : R)).IsIntegral := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := R) (A := A)
  obtain ⟨m, hm⟩ := exists_common_integral_multiple (Rₘ := Rₘ) (Aₘ := Aₘ) M t
    (fun x _ ↦ Algebra.IsIntegral.isIntegral (algebraMap A Aₘ x))
  refine ⟨m, ?_⟩
  let R' := Localization.Away (m : R)
  let A' := Localization.Away (algebraMap R A (m : R))
  let := (Localization.awayMap (algebraMap R A) (m : R)).toAlgebra
  have : IsScalarTower R R' A' :=
    .of_algebraMap_eq' (IsLocalization.lift_comp _).symm
  change (algebraMap R' A').IsIntegral
  rw [algebraMap_isIntegral_iff]
  apply integral_localization_of_images (R := R) (A := A) (r := (m : R))
  apply integral_images_of_adjoin t ht
  exact fun x hx ↦ integral_after_away (hm x hx)

end GroupActions
