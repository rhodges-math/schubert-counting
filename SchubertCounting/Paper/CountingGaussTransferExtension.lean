module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.Minpoly.Basic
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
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
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Polynomial.Ideal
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
# Valuation extensions and algebraic elements

A valuation on a field extends up to equivalence to an extension field by
dominating the local image of its valuation ring. For any nonzero algebraic
element a positive power of its value comes from the base field.
-/

@[expose] public section

namespace Counting

open Polynomial

variable {F E Γ : Type*} [Field F] [Field E] [Algebra F E] [LinearOrderedCommGroupWithZero Γ]

/-- The valuation ring in an extension field may be chosen to dominate the
image of the original valuation ring. -/
theorem exists_equiv_valuation_comap (v : Valuation F Γ) :
    ∃ V : ValuationSubring E, v.IsEquiv (V.valuation.comap (algebraMap F E)) := by
  let f : F →+* E := algebraMap F E
  let A := LocalSubring.map f v.valuationSubring.toLocalSubring
  obtain ⟨V, hV⟩ := A.exists_le_valuationSubring
  refine ⟨V, Valuation.isEquiv_iff_val_le_one.mpr fun {x} => ?_⟩
  change v x ≤ 1 ↔ V.valuation (f x) ≤ 1
  rw [V.valuation_le_one_iff]
  constructor
  · intro hx
    exact hV.1 ⟨x, hx, rfl⟩
  · intro hx
    by_contra h
    have hgt : 1 < v x := lt_of_not_ge h
    have hx0 : x ≠ 0 := by
      intro he
      simp [he] at hgt
    have hxinv : x⁻¹ ∈ v.valuationSubring := by
      rw [v.mem_valuationSubring_iff, map_inv₀, inv_le_one_iff₀]
      exact Or.inr hgt.le
    have hA : f x⁻¹ ∈ A.toSubring := ⟨x⁻¹, hxinv, rfl⟩
    let u : A.toSubring := ⟨_, hA⟩
    let _ : IsLocalHom (Subring.inclusion hV.1) := hV.2
    have hu : IsUnit ((Subring.inclusion hV.1) u) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨⟨f x, hx⟩, Subtype.ext ?_⟩
      change f x⁻¹ * f x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map (Subring.inclusion hV.1) u hu)
    have hymem : (y : E) ∈ v.valuationSubring.toSubring.map f := y.2
    obtain ⟨t, ht, he⟩ := hymem
    have hf : f (x⁻¹ * t) = 1 := by
      have hh := congrArg Subtype.val hy
      change f x⁻¹ * (y : E) = 1 at hh
      simpa only [map_mul, he] using hh
    have hFt : x⁻¹ * t = 1 := f.injective (hf.trans (map_one f).symm)
    have ht' : t = x := by
      have hh := congrArg (fun a : F => x * a) hFt
      simpa [← mul_assoc, mul_inv_cancel₀ hx0] using hh
    exact h ((v.mem_valuationSubring_iff x).mp (ht' ▸ ht))

private theorem power_eq_of_two_terms (v : Valuation E Γ) {x : E} (hx : x ≠ 0)
    {a b : F} (hb : b ≠ 0) {i j : ℕ} (hij : i < j)
    (he : v (algebraMap F E a * x ^ i) = v (algebraMap F E b * x ^ j)) :
    v x ^ (j - i) = v (algebraMap F E (a / b)) := by
  have hnx := (v.ne_zero_iff).mpr hx
  have hnb := (v.ne_zero_iff).mpr ((_root_.map_ne_zero (algebraMap F E)).mpr hb)
  rw [map_div₀, v.map_div, eq_div_iff hnb]
  apply mul_right_cancel₀ (pow_ne_zero i hnx)
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow] at he
  calc
    _ = v (algebraMap F E b) * (v x ^ i * v x ^ (j - i)) := by ac_rfl
    _ = v (algebraMap F E a) * v x ^ i := by
      rw [← pow_add, Nat.add_sub_of_le hij.le, ← he]

/-- In an algebraic extension, every nonzero value has a positive power
which is the value of a nonzero base field element. -/
theorem valuation_power_of_isAlgebraic (v : Valuation E Γ) {x : E}
    (hx : x ≠ 0) (ha : IsAlgebraic F x) :
    ∃ (m : ℕ) (r : F), 0 < m ∧ r ≠ 0 ∧ v x ^ m = v (algebraMap F E r) := by
  classical
  let P := minpoly F x
  have hp : P ≠ 0 := minpoly.ne_zero ha.isIntegral
  let term (i : ℕ) := algebraMap F E (P.coeff i) * x ^ i
  have ht : ∑ i ∈ P.support, term i = 0 := by
    have h := minpoly.aeval F x
    rw [aeval_def, eval₂_eq_sum] at h
    exact h
  obtain ⟨i, hi, hmax⟩ := P.support.exists_max_image (fun i => v (term i))
    (Polynomial.support_nonempty.mpr hp)
  have hterm0 (j : ℕ) (hj : j ∈ P.support) : term j ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero (algebraMap F E)).mpr (Polynomial.mem_support_iff.mp hj))
      (pow_ne_zero _ hx)
  have htie : ∃ j ∈ P.support, j ≠ i ∧ v (term j) = v (term i) := by
    by_contra he
    have hstrict : ∀ j ∈ P.support \ {i}, v (term j) < v (term i) := by
      intro j hj
      have h₁ := (Finset.mem_sdiff.mp hj).1
      have h₂ : j ≠ i := by simpa using (Finset.mem_sdiff.mp hj).2
      exact lt_of_le_of_ne (hmax j h₁) (fun hb => he ⟨j, h₁, h₂, hb⟩)
    have h := v.map_sum_eq_of_lt hi hstrict
    rw [ht, map_zero] at h
    exact ((v.ne_zero_iff).mpr (hterm0 i hi)) h.symm
  obtain ⟨j, hj, hji, he⟩ := htie
  have hci := Polynomial.mem_support_iff.mp hi
  have hcj := Polynomial.mem_support_iff.mp hj
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨i - j, P.coeff j / P.coeff i, Nat.sub_pos_of_lt h, div_ne_zero hcj hci,
      power_eq_of_two_terms v hx hci h he⟩
  · exact ⟨j - i, P.coeff i / P.coeff j, Nat.sub_pos_of_lt h, div_ne_zero hci hcj,
      power_eq_of_two_terms v hx hcj h he.symm⟩

end Counting
