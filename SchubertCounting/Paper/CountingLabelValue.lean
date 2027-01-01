module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.PiLex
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
public import Batteries.Data.List.Pairwise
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# The valuation `ν` on polynomials (§2.6)

The parameters `q = (q_1, …, q_d)` get values `ν q_i = W_i ∈ ℚ^N`, ordered lexicographically.
* `expVal W α = ∑ α_i W_i`, the value of the monomial `q^α`; `rowVal W α` for an integer row.
* `polyVec W f`: the value of a nonzero polynomial over `ℂ`, the least value of a monomial of
  its support (§2.6), as a vector of `ℚ^N` (`0` at `0`).
* `lowExp W f`: an exponent of least value; it is unique when the `W_i` are linearly
  independent (`expVal_injective`), and then the other monomials have strictly larger values
  (`polyVec_lt_expVal`).
-/

@[expose] public section

namespace Counting

open MvPolynomial

variable {d b : ℕ}

/-- The value `α · W = ∑ α_i W_i` of the monomial `q^α` when `ν q_i = W_i`. -/
def expVal (W : Fin d → Fin b → ℚ) (α : Fin d →₀ ℕ) : Fin b → ℚ := ∑ i, (α i : ℚ) • W i

/-- The value `α · W = ∑ α_i W_i` of the Laurent monomial `q^α` with an integer row `α`. -/
def rowVal (W : Fin d → Fin b → ℚ) (α : Fin d → ℤ) : Fin b → ℚ := ∑ i, (α i : ℚ) • W i

/-- **The valuation `ν` on a nonzero polynomial** (§2.6): the least value of a monomial of its
support, as a vector of `ℚ^N` in the lexicographic order (`0` for the zero polynomial). -/
noncomputable def polyVec (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) : Fin b → ℚ :=
  if h : f.support.Nonempty then ofLex (f.support.inf' h fun α => toLex (expVal W α)) else 0

/-- The least value is attained on the support. -/
theorem exists_polyVec (W : Fin d → Fin b → ℚ) {f : MvPolynomial (Fin d) ℂ} (hf : f ≠ 0) :
    ∃ α ∈ f.support, expVal W α = polyVec W f := by
  have h : f.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.1 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨α, hα, he⟩ := Finset.exists_mem_eq_inf' h fun α => toLex (expVal W α)
  refine ⟨α, hα, ?_⟩
  simp only [polyVec, h, ↓reduceDIte, he]
  rfl

/-- The least value is at most the value of every monomial of the support. -/
theorem polyVec_le (W : Fin d → Fin b → ℚ) {f : MvPolynomial (Fin d) ℂ} {α : Fin d →₀ ℕ}
    (hα : α ∈ f.support) : toLex (polyVec W f) ≤ toLex (expVal W α) := by
  have h : f.support.Nonempty := ⟨α, hα⟩
  simp only [polyVec, h, ↓reduceDIte, toLex_ofLex]
  exact Finset.inf'_le _ hα

open Classical in
/-- An exponent of least value in the support (`0` for the zero polynomial). -/
noncomputable def lowExp (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) : Fin d →₀ ℕ :=
  if hf : f = 0 then 0 else Classical.choose (exists_polyVec W hf)

/-- The exponent of least value lies in the support. -/
theorem lowExp_mem (W : Fin d → Fin b → ℚ) {f : MvPolynomial (Fin d) ℂ} (hf : f ≠ 0) :
    lowExp W f ∈ f.support := by
  simp only [lowExp, hf, ↓reduceDIte]
  exact (Classical.choose_spec (exists_polyVec W hf)).1

/-- The exponent of least value has the least value. -/
theorem expVal_lowExp (W : Fin d → Fin b → ℚ) {f : MvPolynomial (Fin d) ℂ} (hf : f ≠ 0) :
    expVal W (lowExp W f) = polyVec W f := by
  simp only [lowExp, hf, ↓reduceDIte]
  exact (Classical.choose_spec (exists_polyVec W hf)).2

/-- The value of a monomial is an integer row value. -/
theorem expVal_eq_rowVal (W : Fin d → Fin b → ℚ) (α : Fin d →₀ ℕ) :
    expVal W α = rowVal W fun i => (α i : ℤ) := by
  simp only [expVal, rowVal, Int.cast_natCast]

/-- The value of a quotient of monomials is the difference of their values. -/
theorem rowVal_sub (W : Fin d → Fin b → ℚ) (α β : Fin d → ℤ) :
    rowVal W (α - β) = rowVal W α - rowVal W β := by
  simp only [rowVal, Pi.sub_apply, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]

/-- Integer row values are determined by the row when the values are independent. -/
theorem rowVal_injective {W : Fin d → Fin b → ℚ} (hW : LinearIndependent ℚ W) :
    Function.Injective (rowVal W) := by
  intro α β h
  have h0 : ∑ i, ((α i : ℚ) - β i) • W i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  have := Fintype.linearIndependent_iff.1 hW _ h0
  funext i
  exact_mod_cast sub_eq_zero.1 (this i)

/-- Monomial values are determined by the exponent when the values are independent. -/
theorem expVal_injective {W : Fin d → Fin b → ℚ} (hW : LinearIndependent ℚ W) :
    Function.Injective (expVal W) := by
  intro α β h
  rw [expVal_eq_rowVal, expVal_eq_rowVal] at h
  have := rowVal_injective hW h
  ext i
  exact_mod_cast congrFun this i

/-- With independent values, every other monomial of the support has a strictly larger
value: the lowest term is unique. -/
theorem polyVec_lt_expVal {W : Fin d → Fin b → ℚ} (hW : LinearIndependent ℚ W)
    {f : MvPolynomial (Fin d) ℂ} {α : Fin d →₀ ℕ} (hα : α ∈ f.support)
    (hne : α ≠ lowExp W f) : toLex (polyVec W f) < toLex (expVal W α) := by
  have hf : f ≠ 0 := by rintro rfl; simp at hα
  refine lt_of_le_of_ne (polyVec_le W hα) fun h => hne ?_
  refine expVal_injective hW ?_
  rw [expVal_lowExp W hf]
  exact (toLex_inj.1 h).symm

/-- Integer row values lie in the span of the values. -/
theorem rowVal_mem_span (W : Fin d → Fin b → ℚ) (α : Fin d → ℤ) :
    rowVal W α ∈ Submodule.span ℚ (Set.range W) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Values of polynomials lie in the span of the values. -/
theorem polyVec_mem_span (W : Fin d → Fin b → ℚ) (f : MvPolynomial (Fin d) ℂ) :
    polyVec W f ∈ Submodule.span ℚ (Set.range W) := by
  by_cases hf : f = 0
  · subst hf
    simp only [polyVec, MvPolynomial.support_zero, Finset.not_nonempty_empty, ↓reduceDIte]
    exact Submodule.zero_mem _
  · rw [← expVal_lowExp W hf, expVal_eq_rowVal]
    exact rowVal_mem_span W _

end Counting
