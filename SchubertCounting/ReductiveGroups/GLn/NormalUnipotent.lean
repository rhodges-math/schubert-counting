module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.LinearCombination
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
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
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
# Normal subgroups of `GL_n` consisting of unipotent matrices are trivial

Let `F` be a field and let `N` be a normal subgroup of `GL_n(F)` all of whose elements are
unipotent. Then `N` is trivial.

A unipotent matrix has trace `n`. Suppose `u = 1 + x ∈ N` with `x ≠ 0`. Since `x` is nilpotent
it is not diagonal, so `x_ab ≠ 0` for some `a ≠ b`. Put `E = c e_ba` with `c = x_ab⁻¹`, so
`E² = 0`, and `h = 1 + E`. Then `u · h u h⁻¹ ∈ N`, while a direct computation using
`tr x = tr x² = 0` gives `tr(u · h u h⁻¹) = n - (c x_ab)² = n - 1`, a contradiction.

This elementary argument replaces the usual appeal to Kolchin's fixed-point theorem
(a unipotent group fixes a nonzero vector; the fixed space of a normal subgroup is stable, hence
everything by irreducibility of the standard representation).

## Main declarations

* `ReductiveGroups.GLn.trace_eq_card_of_isNilpotent_sub_one`: unipotent matrices have trace `n`.
* `ReductiveGroups.GLn.eq_bot_of_normal_of_forall_isNilpotent`: a normal subgroup of unipotent
  matrices is trivial.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§4.8 and 11.21.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §§17.5 and 19.5.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §§2.4 and 7.6.
-/

@[expose] public section

namespace ReductiveGroups.GLn

open Matrix

variable {F : Type*} [Field F] {n : ℕ}

/-- A unipotent matrix has trace `n`. -/
theorem trace_eq_card_of_isNilpotent_sub_one {g : Matrix (Fin n) (Fin n) F}
    (hg : IsNilpotent (g - 1)) : g.trace = n := by
  have h := (Matrix.isNilpotent_trace_of_isNilpotent hg).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_eq_zero] at h
  exact h

/-- A nonzero nilpotent matrix over a field has a nonzero off-diagonal entry. -/
theorem exists_offDiagonal_ne_zero {x : Matrix (Fin n) (Fin n) F} (hx : IsNilpotent x)
    (hx0 : x ≠ 0) : ∃ a b, a ≠ b ∧ x a b ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hdiag : x = Matrix.diagonal fun i => x i i := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hab]
      exact hcon a b hab
  apply hx0
  obtain ⟨k, hk⟩ := hx
  rw [hdiag, Matrix.diagonal_pow] at hk
  rw [hdiag]
  ext a b
  have hnil : IsNilpotent (x a a) := ⟨k, by simpa using congrFun (congrFun hk a) a⟩
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, hnil.eq_zero]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hab]
    rfl

/-- The trace identity behind the triviality of normal unipotent subgroups. -/
theorem trace_conj_product (x E : Matrix (Fin n) (Fin n) F) (hE : E * E = 0)
    (hx : x.trace = 0) (hx2 : (x * x).trace = 0) :
    ((1 + x) * ((1 + E) * (1 + x) * (1 - E))).trace = n - (x * E * x * E).trace := by
  have hexp : (1 + x) * ((1 + E) * (1 + x) * (1 - E)) =
      1 + x + x + x * x + (E * x - x * E) + (x * E * x - x * x * E) - E * x * E -
        x * E * x * E - (E * E + x * (E * E)) := by
    noncomm_ring
  rw [hexp, hE, Matrix.mul_zero, add_zero]
  have h1 : (E * x - x * E).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have h2 : (x * E * x - x * x * E).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_cycle, Matrix.mul_assoc, sub_self]
  have h3 : (E * x * E).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hE, Matrix.zero_mul, Matrix.trace_zero]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, hx, hx2,
    h1, h2, h3, Matrix.trace_zero]
  ring

/-- **A normal subgroup of `GL_n(F)` consisting of unipotent matrices is trivial.** -/
theorem eq_bot_of_normal_of_forall_isNilpotent (N : Subgroup (GL (Fin n) F)) [hN : N.Normal]
    (hnil : ∀ g ∈ N, IsNilpotent ((g : Matrix (Fin n) (Fin n) F) - 1)) : N = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  by_contra hne
  set x : Matrix (Fin n) (Fin n) F := (u : Matrix (Fin n) (Fin n) F) - 1 with hxdef
  have hu' : (u : Matrix (Fin n) (Fin n) F) = 1 + x := by
    rw [hxdef, add_sub_cancel]
  have hx0 : x ≠ 0 := by
    intro h
    apply hne
    apply Units.ext
    rw [hu', h, add_zero, Units.val_one]
  obtain ⟨a, b, hab, hxab⟩ := exists_offDiagonal_ne_zero (hnil u hu) hx0
  have htx : x.trace = 0 := by
    have h := trace_eq_card_of_isNilpotent_sub_one (hnil u hu)
    rw [hu', Matrix.trace_add, Matrix.trace_one, Fintype.card_fin] at h
    linear_combination h
  have htx2 : (x * x).trace = 0 := by
    have h := trace_eq_card_of_isNilpotent_sub_one (hnil (u * u) (N.mul_mem hu hu))
    have hexp : (1 + x) * (1 + x) = 1 + x + x + x * x := by noncomm_ring
    rw [Units.val_mul, hu', hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_one, Fintype.card_fin, htx] at h
    linear_combination h
  set c : F := (x a b)⁻¹ with hc
  set E : Matrix (Fin n) (Fin n) F := Matrix.single b a c with hEdef
  have hE : E * E = 0 := by simp [hEdef, hab]
  have hEinv : (1 + E) * (1 - E) = 1 := by
    rw [show (1 + E) * (1 - E) = 1 - E * E by noncomm_ring, hE, sub_zero]
  have hEinv' : (1 - E) * (1 + E) = 1 := by
    rw [show (1 - E) * (1 + E) = 1 - E * E by noncomm_ring, hE, sub_zero]
  let h : GL (Fin n) F := ⟨1 + E, 1 - E, hEinv, hEinv'⟩
  have hconj : h * u * h⁻¹ ∈ N := hN.conj_mem u hu h
  have htr := trace_eq_card_of_isNilpotent_sub_one (hnil _ (N.mul_mem hu hconj))
  have hcoe : ((u * (h * u * h⁻¹) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      (1 + x) * ((1 + E) * (1 + x) * (1 - E)) := by
    simp only [Units.val_mul, hu']
    rfl
  have hxExE : (x * E * x * E).trace = 1 := by
    rw [Matrix.mul_assoc x E x, Matrix.mul_assoc, hEdef, Matrix.single_mul_mul_single,
      Matrix.trace_mul_single]
    have hxab' : x a b ≠ 0 := hxab
    rw [op_smul_eq_mul, hc]
    field_simp
  rw [hcoe, trace_conj_product x E hE htx htx2, hxExE] at htr
  have h10 : (1 : F) = 0 := by linear_combination -htr
  exact one_ne_zero h10

end GLn
