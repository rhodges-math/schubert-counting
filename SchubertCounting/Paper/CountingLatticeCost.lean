module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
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
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.SetLike
public import Mathlib.Tactic.TypeStar

/-!
# Integer costs: the leading digit decides the sign

An integer vector `(v_1, …, v_N)` is read as the integer `∑ v_i R^{N-i}` (`digitVal R`, on
the list of the `v_i`). If every digit has absolute value at most `D` with `2D < R`, the leading
nonzero digit determines the sign (`digitVal_pos_iff`, `digitVal_eq_zero_iff`): the sum of the
later contributions is smaller in absolute value than one unit at the leading digit
(`two_mul_abs_digitVal_lt`). Since `digitVal R` is additive, distinct vectors
whose difference has digits in `[-D, D]` keep their lexicographic order.
-/

@[expose] public section

namespace Counting

/-- The integer `∑ v_i R^{N-i}` read from the digits `v_1, …, v_N`. -/
def digitVal (R : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x * R ^ xs.length + digitVal R xs

/-- The first nonzero digit is positive (lexicographic positivity). -/
def LexPos : List ℤ → Prop
  | [] => False
  | x :: xs => 0 < x ∨ (x = 0 ∧ LexPos xs)

/-- The later digits weigh less than one unit at the leading digit:
`2 |∑ v_i R^{N-i}| < R^N`. -/
theorem two_mul_abs_digitVal_lt {R D : ℤ} (hR : 2 * D < R) (hD : 0 ≤ D) :
    ∀ xs : List ℤ, (∀ x ∈ xs, |x| ≤ D) → 2 * |digitVal R xs| < R ^ xs.length
  | [], _ => by simp [digitVal]
  | x :: xs, hx => by
    have ih := two_mul_abs_digitVal_lt hR hD xs fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have hxD := hx x List.mem_cons_self
    have hpos : 0 < R ^ xs.length := pow_pos (by linarith) _
    have h1 : |x * R ^ xs.length| ≤ D * R ^ xs.length := by
      rw [abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hxD hpos.le
    have h2 := abs_add_le (x * R ^ xs.length) (digitVal R xs)
    simp only [digitVal, List.length_cons, pow_succ]
    nlinarith

/-- The leading nonzero digit determines positivity. -/
theorem digitVal_pos_iff {R D : ℤ} (hR : 2 * D < R) (hD : 0 ≤ D) :
    ∀ xs : List ℤ, (∀ x ∈ xs, |x| ≤ D) → (0 < digitVal R xs ↔ LexPos xs)
  | [], _ => by simp [digitVal, LexPos]
  | x :: xs, hx => by
    have hxs : ∀ y ∈ xs, |y| ≤ D := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have ih := digitVal_pos_iff hR hD xs hxs
    have hb := two_mul_abs_digitVal_lt hR hD xs hxs
    have hab := abs_le.1 (le_refl |digitVal R xs|)
    have hpos : 0 < R ^ xs.length := pow_pos (by linarith) _
    simp only [digitVal, LexPos]
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    · have : x * R ^ xs.length ≤ -R ^ xs.length := by nlinarith
      constructor
      · intro h; exfalso; linarith [abs_le.1 (le_refl |digitVal R xs|)]
      · rintro (h | ⟨h, _⟩) <;> omega
    · subst heq; simp [ih]
    · have : R ^ xs.length ≤ x * R ^ xs.length := by nlinarith
      exact ⟨fun _ => Or.inl hgt, fun _ => by linarith⟩

/-- The value vanishes only for the zero vector. -/
theorem digitVal_eq_zero_iff {R D : ℤ} (hR : 2 * D < R) (hD : 0 ≤ D) :
    ∀ xs : List ℤ, (∀ x ∈ xs, |x| ≤ D) → (digitVal R xs = 0 ↔ ∀ x ∈ xs, x = 0)
  | [], _ => by simp [digitVal]
  | x :: xs, hx => by
    have hxs : ∀ y ∈ xs, |y| ≤ D := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have ih := digitVal_eq_zero_iff hR hD xs hxs
    have hb := two_mul_abs_digitVal_lt hR hD xs hxs
    have hpos : 0 < R ^ xs.length := pow_pos (by linarith) _
    simp only [digitVal, List.mem_cons, forall_eq_or_imp]
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    · have : x * R ^ xs.length ≤ -R ^ xs.length := by nlinarith
      have := le_abs_self (digitVal R xs)
      constructor
      · intro h; exfalso; linarith
      · rintro ⟨h, _⟩; omega
    · subst heq; simp [ih]
    · have : R ^ xs.length ≤ x * R ^ xs.length := by nlinarith
      have := neg_abs_le (digitVal R xs)
      constructor
      · intro h; exfalso; linarith
      · rintro ⟨h, _⟩; omega

end Counting
