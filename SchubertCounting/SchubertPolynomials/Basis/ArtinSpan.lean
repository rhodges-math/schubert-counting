module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.PNat.Basic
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
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Artin-bounded monomials

## Main definitions

* `IsArtinExponent n a` bounds each exponent by `n - i` at positive index `i`.
* `artinSpan R n` is the submodule spanned by these monomials over a commutative semiring.

## Main results

* `artinSpan_eq_span` identifies the support submodule with the bounded monomial span.
* `mem_artinSpan_iff_degree` characterizes membership by separate variable degrees.
* `exists_mem_artinSpan` places every polynomial in some Artin span.

## Implementation notes

Variables have positive integer indices. Natural subtraction makes exponents zero beyond `n`.
The support definition and monomial-span characterization remain valid for trivial coefficients.

## References

* I. G. Macdonald, *Notes on Schubert polynomials*, Chapter IV.
-/

@[expose] public section

namespace SchubertPolynomial

noncomputable section

variable {R : Type*} [CommSemiring R]

/-- An exponent is Artin-bounded at size `n` when its exponent at `i` is at most `n - i`. -/
def IsArtinExponent (n : ℕ) (a : ℕ+ →₀ ℕ) : Prop :=
  ∀ i : ℕ+, a i ≤ n - (i : ℕ)

/-- Zero exponents are Artin-bounded at every size. -/
@[simp] theorem isArtinExponent_zero (n : ℕ) : IsArtinExponent n 0 := by
  intro i
  exact Nat.zero_le _

/-- An exponent remains Artin-bounded when the size increases. -/
theorem IsArtinExponent.mono {m n : ℕ} {a : ℕ+ →₀ ℕ}
    (ha : IsArtinExponent m a) (hmn : m ≤ n) : IsArtinExponent n a := by
  intro i
  exact (ha i).trans (Nat.sub_le_sub_right hmn _)

/-- The Artin span consists of polynomials supported on Artin-bounded exponents. -/
def artinSpan (R : Type*) [CommSemiring R] (n : ℕ) : Submodule R (MvPolynomial ℕ+ R) :=
  AddMonoidAlgebra.supported R R {a | IsArtinExponent n a}

/-- The Artin span is the span of its coefficient-one bounded monomials. -/
theorem artinSpan_eq_span (n : ℕ) :
    artinSpan R n = Submodule.span R
      ((fun a : ℕ+ →₀ ℕ => MvPolynomial.monomial a (1 : R)) ''
        {a | IsArtinExponent n a}) := by
  exact AddMonoidAlgebra.supported_eq_span_single R _

/-- Artin-span membership is precisely the bound on every supported exponent. -/
theorem mem_artinSpan_iff (n : ℕ) (p : MvPolynomial ℕ+ R) :
    p ∈ artinSpan R n ↔ ∀ a ∈ p.support, IsArtinExponent n a := by
  rfl

/-- Artin-span membership is equivalent to the separate bounds on variable degrees. -/
theorem mem_artinSpan_iff_degree (n : ℕ) (p : MvPolynomial ℕ+ R) :
    p ∈ artinSpan R n ↔ ∀ i : ℕ+, p.degreeOf i ≤ n - (i : ℕ) := by
  rw [mem_artinSpan_iff]
  constructor
  · intro hp i
    exact MvPolynomial.degreeOf_le_iff.mpr fun a ha => hp a ha i
  · intro hp a ha i
    exact MvPolynomial.degreeOf_le_iff.mp (hp i) a ha

/-- A bounded monomial with any coefficient lies in the Artin span. -/
theorem monomial_mem_artinSpan {n : ℕ} {a : ℕ+ →₀ ℕ}
    (ha : IsArtinExponent n a) (r : R) :
    MvPolynomial.monomial a r ∈ artinSpan R n := by
  change Finsupp.single a r ∈ Finsupp.supported R R {a | IsArtinExponent n a}
  exact Finsupp.single_mem_supported R r ha

private theorem exponent_bound (a : ℕ+ →₀ ℕ) :
    IsArtinExponent (a.support.sup fun i => (i : ℕ) + a i) a := by
  classical
  intro i
  by_cases hi : a i = 0
  · rw [hi]
    exact Nat.zero_le _
  · have hle := Finset.le_sup (f := fun i : ℕ+ => (i : ℕ) + a i)
      (Finsupp.mem_support_iff.mpr hi)
    omega

/-- Every finite polynomial belongs to the Artin span of some size. -/
theorem exists_mem_artinSpan (p : MvPolynomial ℕ+ R) : ∃ n, p ∈ artinSpan R n := by
  classical
  refine ⟨p.support.sup fun a => a.support.sup fun i => (i : ℕ) + a i, ?_⟩
  rw [mem_artinSpan_iff]
  intro a ha
  exact (exponent_bound a).mono
    (Finset.le_sup (f := fun a : ℕ+ →₀ ℕ => a.support.sup fun i => (i : ℕ) + a i) ha)

end

end SchubertPolynomial
