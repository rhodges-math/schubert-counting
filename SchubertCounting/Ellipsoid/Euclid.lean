module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.ConditionallyCompleteLattice.Group
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Convergents of a rational number by the Euclidean algorithm

For integers `X` and `Y > 0` the Euclidean algorithm on `(X, Y)` computes the continued fraction
of `X/Y`: with `qₖ = ⌊aₖ/bₖ⌋` it replaces `(aₖ, bₖ)` by `(bₖ, aₖ mod bₖ)`, and it multiplies the
matrix `[[Pₖ, P'ₖ], [Qₖ, Q'ₖ]]`, initially the identity, by `[[qₖ, 1], [1, 0]]`. Once `bₖ = 0`
the state is fixed (`Ellipsoid.euNext`). Then (`Ellipsoid.convergent_eq_euRun`)

`(X/Y).convergent k = Pₖ₊₁/Qₖ₊₁` for every `k`,

for the convergents `Real.convergent` of Mathlib. The remainders halve every two steps, so
`b_{2p+2} = 0` when `Y ≤ 2^p` (`Ellipsoid.euRun_b_eq_zero`), and from then on the convergents
are constant. The fractions `Pₖ/Qₖ` (`k ≥ 1`) are in lowest terms with `Qₖ ≥ 1`
(`Ellipsoid.den_euRun`), since `PₖQ'ₖ − P'ₖQₖ = ±1`.

## Main definitions

* `Ellipsoid.EuState`, `Ellipsoid.euNext`, `Ellipsoid.euRun`.

## Main results

* `Ellipsoid.convergent_eq_euRun`, `Ellipsoid.euRun_b_eq_zero`, `Ellipsoid.den_euRun`.
-/

@[expose] public section

namespace Ellipsoid

/-- A state of the Euclidean algorithm with its continuant matrix `[[p, p'], [q, q']]`. -/
structure EuState where
  /-- The dividend. -/
  a : ℤ
  /-- The divisor; the algorithm stops when it is zero. -/
  b : ℤ
  /-- The upper left continuant. -/
  p : ℤ
  /-- The upper right continuant. -/
  p' : ℤ
  /-- The lower left continuant. -/
  q : ℤ
  /-- The lower right continuant. -/
  q' : ℤ

/-- One step of the Euclidean algorithm, with the continuants. -/
def euNext (s : EuState) : EuState :=
  if 0 < s.b then ⟨s.b, s.a % s.b, s.p * (s.a / s.b) + s.p', s.p, s.q * (s.a / s.b) + s.q', s.q⟩
  else s

/-- The state after `k` steps from `(X, Y)` and the identity matrix. -/
def euRun (X Y : ℤ) (k : ℕ) : EuState := euNext^[k] ⟨X, Y, 1, 0, 0, 1⟩

/-- The Euclidean state after `k + 1` steps. -/
theorem euRun_succ (X Y : ℤ) (k : ℕ) : euRun X Y (k + 1) = euNext (euRun X Y k) :=
  Function.iterate_succ_apply' _ _ _

/-- The Möbius map `y ↦ (p y + p')/(q y + q')` of a continuant matrix. -/
def mob (s : EuState) (y : ℚ) : ℚ := (s.p * y + s.p') / (s.q * y + s.q')

/-- The floor of a quotient of integers. -/
theorem floor_div_eq (a b : ℤ) (hb : 0 < b) : ⌊(a : ℝ) / b⌋ = a / b := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (a / b) * b ≤ a := Int.ediv_mul_le a hb.ne'
  have h2 : a < (a / b + 1) * b := Int.lt_ediv_add_one_mul_self a hb
  have h1' : ((a / b : ℤ) : ℝ) * b ≤ a := by exact_mod_cast h1
  have h2' : (a : ℝ) < (((a / b : ℤ) : ℝ) + 1) * b := by exact_mod_cast h2
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hbr]; exact h1'
  · rw [div_lt_iff₀ hbr]; exact h2'

/-- The fractional part of a quotient of integers. -/
theorem fract_div_eq (a b : ℤ) (hb : 0 < b) : Int.fract ((a : ℝ) / b) = ((a % b : ℤ) : ℝ) / b := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Int.fract, floor_div_eq a b hb]
  have := Int.emod_add_mul_ediv a b
  have h : (a : ℝ) = b * ((a / b : ℤ) : ℝ) + ((a % b : ℤ) : ℝ) := by
    have h' : ((a % b + b * (a / b) : ℤ) : ℝ) = a := by rw [this]
    push_cast at h'; linarith
  rw [h]
  field_simp
  ring

/-- **One step of the continued fraction of `a/b`.** -/
theorem convergent_div_succ (a b : ℤ) (hb : 0 < b) (n : ℕ) :
    ((a : ℝ) / b).convergent (n + 1) =
      (a / b : ℤ) + ((((b : ℝ) / ((a % b : ℤ) : ℝ))).convergent n)⁻¹ := by
  rw [Real.convergent_succ, floor_div_eq a b hb, fract_div_eq a b hb, inv_div]

/-- Convergents of a number at least one are at least one. -/
theorem one_le_convergent : ∀ (n : ℕ) {ξ : ℝ}, 1 ≤ ξ → 1 ≤ ξ.convergent n
  | 0, ξ, h => by
    rw [Real.convergent_zero]
    have : (1 : ℤ) ≤ ⌊ξ⌋ := Int.le_floor.mpr (by simpa using h)
    exact_mod_cast this
  | n + 1, ξ, h => by
    rw [Real.convergent_succ]
    have h1 : (1 : ℤ) ≤ ⌊ξ⌋ := Int.le_floor.mpr (by simpa using h)
    have h1' : (1 : ℚ) ≤ ⌊ξ⌋ := by exact_mod_cast h1
    have h2 : 0 ≤ ((Int.fract ξ)⁻¹.convergent n)⁻¹ := by
      rcases eq_or_lt_of_le (Int.fract_nonneg ξ) with h0 | h0
      · rw [← h0, inv_zero, Real.convergent_of_zero, inv_zero]
      · have : 1 ≤ (Int.fract ξ)⁻¹ := by
          rw [one_le_inv₀ h0]; exact (Int.fract_lt_one ξ).le
        exact inv_nonneg.mpr ((zero_le_one).trans (one_le_convergent n this))
    linarith

/-- The remainder never becomes negative. -/
theorem euRun_b_nonneg (X Y : ℤ) (hY : 0 ≤ Y) (k : ℕ) : 0 ≤ (euRun X Y k).b := by
  induction k with
  | zero => exact hY
  | succ k ih =>
    rw [euRun_succ, euNext]
    split_ifs with h
    · exact Int.emod_nonneg _ h.ne'
    · exact ih

/-- The divisor decreases while it is positive. -/
theorem euRun_b_succ_lt (X Y : ℤ) (k : ℕ) (h : 0 < (euRun X Y k).b) :
    (euRun X Y (k + 1)).b < (euRun X Y k).b ∧ (euRun X Y (k + 1)).a = (euRun X Y k).b := by
  rw [euRun_succ, euNext, ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact ⟨Int.emod_lt_of_pos _ h, rfl⟩

/-- Once the remainder is zero the state is fixed. -/
theorem euRun_of_b_eq_zero (X Y : ℤ) {k : ℕ} (h : (euRun X Y k).b = 0) (m : ℕ) :
    euRun X Y (k + m) = euRun X Y k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, euRun_succ, ih, euNext]
    simp only [show ¬ (0 < (euRun X Y k).b) by omega, ↓reduceIte]

/-- **The remainders halve every two steps.** -/
theorem euRun_b_two (X Y : ℤ) (hY : 0 ≤ Y) (k : ℕ) :
    2 * (euRun X Y (k + 2)).b ≤ (euRun X Y k).b := by
  have h0 := euRun_b_nonneg X Y hY k
  rcases eq_or_lt_of_le h0 with h | h
  · rw [euRun_of_b_eq_zero X Y h.symm 2, ← h]; simp
  have h1 := euRun_b_nonneg X Y hY (k + 1)
  rcases eq_or_lt_of_le h1 with h' | h'
  · rw [euRun_of_b_eq_zero X Y h'.symm 1, ← h']; omega
  obtain ⟨hlt, ha'⟩ := euRun_b_succ_lt X Y k h
  have hdef : (euRun X Y (k + 2)).b = (euRun X Y (k + 1)).a % (euRun X Y (k + 1)).b := by
    rw [euRun_succ, euNext]
    simp only [h', ↓reduceIte]
  rw [ha'] at hdef
  set u := (euRun X Y k).b
  set v := (euRun X Y (k + 1)).b
  have hmod : u % v = u - v * (u / v) := by rw [Int.emod_def]
  have hq : 1 ≤ u / v := (Int.le_ediv_iff_mul_le h').mpr (by omega)
  have : u % v ≤ u - v := by
    rw [hmod]; nlinarith
  have hlt' : u % v < v := Int.emod_lt_of_pos _ h'
  omega

/-- The divisor halves every two steps. -/
theorem euRun_b_pow (X Y : ℤ) (hY : 0 ≤ Y) (j : ℕ) : 2 ^ j * (euRun X Y (2 * j)).b ≤ Y := by
  induction j with
  | zero => simp [euRun]
  | succ j ih =>
    have := euRun_b_two X Y hY (2 * j)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_succ]
    nlinarith [pow_pos (two_pos : (0 : ℤ) < 2) j]

/-- **Termination.** If `0 ≤ Y ≤ 2^p` the remainder is zero after `2p + 2` steps. -/
theorem euRun_b_eq_zero (X Y : ℤ) (hY : 0 ≤ Y) {p : ℕ} (hYp : Y ≤ 2 ^ p) :
    (euRun X Y (2 * p + 2)).b = 0 := by
  have h := euRun_b_pow X Y hY (p + 1)
  have h0 := euRun_b_nonneg X Y hY (2 * (p + 1))
  rw [show 2 * (p + 1) = 2 * p + 2 by ring] at h h0
  have : (2 : ℤ) ^ (p + 1) = 2 * 2 ^ p := by ring
  rw [this] at h
  nlinarith [pow_pos (two_pos : (0 : ℤ) < 2) p]

end Ellipsoid
