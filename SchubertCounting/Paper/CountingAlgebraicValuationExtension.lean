module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Algebraic.Defs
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

/-! # Extending valuations and comparing value groups along algebraic extensions -/

@[expose] public section

namespace Counting

variable {F L Γ : Type*} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

/-- A valuation extends to the overfield, with its restriction equivalent to
the original valuation on its value group. -/
theorem valuation_has_extension (v : Valuation F Γ) :
    ∃ W : ValuationSubring L, v.IsEquiv (W.valuation.comap (algebraMap F L)) := by
  let V := v.valuationSubring
  let _ : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)
  let f := (algebraMap F L).comp V.toSubring.subtype
  obtain ⟨W, hin, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨W, Valuation.isEquiv_of_val_le_one ?_⟩
  intro x
  change v x ≤ 1 ↔ W.valuation (algebraMap F L x) ≤ 1
  rw [W.valuation_le_one_iff]
  constructor
  · intro hx
    exact hin (⟨x, hx⟩ : V)
  · intro hx
    by_contra! hv
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [Valuation.map_zero] at hv
      exact (not_lt_of_ge zero_le_one) hv
    have hvInv : v x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hv
    let z : V := ⟨x⁻¹, hvInv.le⟩
    let b : W := ⟨algebraMap F L x, hx⟩
    let φ := f.codRestrict W.toSubring hin
    have hMul : φ z * b = 1 := by
      apply Subtype.ext
      change algebraMap F L (x⁻¹) * algebraMap F L x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    let _ : IsLocalHom φ := hlocal
    have hz : IsUnit z := IsUnit.of_map φ z (IsUnit.of_mul_eq_one b hMul)
    have hOne := (V.valuation_eq_one_iff z).mp hz
    have hvOne := (Valuation.isEquiv_valuation_valuationSubring v).eq_one_iff_eq_one.2 hOne
    exact hvInv.ne hvOne

private theorem power_eq_valuation_of_term_tie (v : Valuation L Γ) (x : L)
    (hx : x ≠ 0) (a b : F) (hb : b ≠ 0) (i j : ℕ) (hij : i < j)
    (htie : v (algebraMap F L a * x ^ i) = v (algebraMap F L b * x ^ j)) :
    v x ^ (j - i) = v (algebraMap F L (a / b)) := by
  have hB : v (algebraMap F L b) ≠ 0 :=
    (map_ne_zero v).mpr ((map_ne_zero (algebraMap F L)).mpr hb)
  have hP : v x ^ i ≠ 0 := pow_ne_zero _ ((map_ne_zero v).mpr hx)
  simp only [map_div₀]
  apply (eq_div_iff hB).2
  apply mul_left_cancel₀ hP
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow,
    show v x ^ j = v x ^ i * v x ^ (j - i) by
      rw [← pow_add, Nat.add_sub_of_le hij.le]] at htie
  calc
    _ = v (algebraMap F L b) * (v x ^ i * v x ^ (j - i)) := by ac_rfl
    _ = v (algebraMap F L a) * v x ^ i := htie.symm
    _ = _ := mul_comm _ _

/-- Every nonzero value of an algebraic element has a positive power in the
value group of the base. A zero polynomial evaluation forces two terms with
the same maximal value. -/
theorem valuation_algebraic_power_in_range (v : Valuation L Γ) (x : L)
    (hx : x ≠ 0) (ha : IsAlgebraic F x) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : F, a ≠ 0 ∧ v x ^ m = v (algebraMap F L a) := by
  classical
  obtain ⟨p, hp, hroot⟩ := ha
  let term (i : ℕ) := algebraMap F L (p.coeff i) * x ^ i
  have hs : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  have hz : ∑ i ∈ p.support, term i = 0 := by
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, term] using hroot
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support (fun i => v (term i)) hs
  obtain ⟨i, hi, hij, htie⟩ : ∃ i ∈ p.support, i ≠ j ∧ v (term i) = v (term j) := by
    by_contra! he
    have hstrict (i : ℕ) (hi : i ∈ p.support \ {j}) : v (term i) < v (term j) :=
      lt_of_le_of_ne (hmax i (Finset.mem_sdiff.mp hi).1)
        (he i (Finset.mem_sdiff.mp hi).1 (by simpa using (Finset.mem_sdiff.mp hi).2))
    have hb := v.map_sum_eq_of_lt hj hstrict
    have hj0 : term j ≠ 0 :=
      mul_ne_zero ((map_ne_zero (algebraMap F L)).mpr (Polynomial.mem_support_iff.mp hj))
        (pow_ne_zero _ hx)
    rw [hz, v.map_zero] at hb
    have hVj : v (term j) ≠ 0 := (map_ne_zero v).mpr hj0
    exact hVj hb.symm
  have hi0 := Polynomial.mem_support_iff.mp hi
  have hj0 := Polynomial.mem_support_iff.mp hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact ⟨j - i, Nat.sub_pos_of_lt hij, _, div_ne_zero hi0 hj0,
      power_eq_valuation_of_term_tie v x hx _ _ hj0 i j hij htie⟩
  · exact ⟨i - j, Nat.sub_pos_of_lt hji, _, div_ne_zero hj0 hi0,
      power_eq_valuation_of_term_tie v x hx _ _ hi0 j i hji htie.symm⟩

end Counting
