module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.Nilpotent.Exp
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
public import Lean.Meta.CompletionName
public import Lean.Meta.DiscrTree.Main
public import Lean.Meta.Hint
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Assert
public import Lean.Meta.Tactic.Clear
public import Lean.Meta.Tactic.Simp.Attr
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.TypeStar

/-!
# Nilpotent Power Interpolation

A finite falling-factorial interpolation of natural powers of a
unipotent element in an associative algebra. -/

@[expose] public section

noncomputable section
namespace ReductiveGroups

variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]

/-- A finite polynomial expression in `t`, with coefficients in powers
of the nilpotent element `N`. -/
def nilpotentPowerCurve (r : ℕ) (N : A) (t : K) : A :=
  ∑ k ∈ Finset.range r,
    ((descPochhammer K k).eval t / (k.factorial : K)) • N ^ k

/-- A polynomial over the possibly noncommutative coefficient
ring `A` whose evaluation along central scalar parameters is the curve. -/
def nilpotentPowerPolynomial (r : ℕ) (N : A) : Polynomial A :=
  ∑ k ∈ Finset.range r,
    Polynomial.C ((k.factorial : K)⁻¹ • N ^ k) *
      (descPochhammer K k).map (algebraMap K A)

omit [CharZero K] in
/-- The equality is

```lean
(nilpotentPowerPolynomial (K := K) r N).eval (algebraMap K A t) =
      nilpotentPowerCurve (K := K) r N t
```
-/
theorem nilpotentPowerPolynomial_eval (r : ℕ) (N : A) (t : K) :
    (nilpotentPowerPolynomial (K := K) r N).eval (algebraMap K A t) =
      nilpotentPowerCurve (K := K) r N t := by
  unfold nilpotentPowerPolynomial nilpotentPowerCurve
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.eval_C_mul, Polynomial.eval_map,
    Polynomial.eval₂_at_apply]
  rw [Algebra.smul_def, Algebra.smul_def]
  simpa only [div_eq_mul_inv, map_mul, mul_assoc] using
    (Algebra.commutes ((descPochhammer K k).eval t)
      (algebraMap K A ((k.factorial : K)⁻¹) * N ^ k)).symm

omit [CharZero K] in
private theorem one_add_pow_binomial (N : A) (m : ℕ) :
    (1 + N) ^ m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : K) • N ^ k := by
  rw [Commute.add_pow (Commute.one_left N) m]
  rw [← Finset.sum_range_reflect
    (fun k => (1 : A) ^ k * N ^ (m - k) * (m.choose k : A)) (m + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel_right, one_pow, one_mul]
  have hsub : m - (m - k) = k := by omega
  rw [hsub, Nat.choose_symm hkm]
  rw [Algebra.smul_def]
  simpa only [map_natCast, Nat.cast_ofNat] using
    (Nat.cast_comm (m.choose k) (N ^ k)).symm

private theorem sum_binomial_truncate (N : A) (r m : ℕ)
    (hNr : N ^ r = 0) :
    (∑ k ∈ Finset.range r, (m.choose k : K) • N ^ k) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : K) • N ^ k := by
  by_cases h : r ≤ m + 1
  ·
    have htail : (∑ k ∈ Finset.range ((m + 1) - r),
        (m.choose (r + k) : K) • N ^ (r + k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [pow_eq_zero_of_le (Nat.le_add_right r k) hNr, smul_zero]
    calc
      (∑ k ∈ Finset.range r, (m.choose k : K) • N ^ k) =
          (∑ k ∈ Finset.range r, (m.choose k : K) • N ^ k) + 0 := by rw [add_zero]
      _ = (∑ k ∈ Finset.range r, (m.choose k : K) • N ^ k) +
          (∑ k ∈ Finset.range ((m + 1) - r),
            (m.choose (r + k) : K) • N ^ (r + k)) := by rw [htail]
      _ = ∑ k ∈ Finset.range (m + 1), (m.choose k : K) • N ^ k := by
        rw [← Finset.sum_range_add, Nat.add_sub_of_le h]
  · have h' : m + 1 ≤ r := by omega
    have htail : (∑ k ∈ Finset.range (r - (m + 1)),
        (m.choose (m + 1 + k) : K) • N ^ (m + 1 + k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Nat.choose_eq_zero_of_lt (by omega : m < m + 1 + k)]
      simp
    calc
      (∑ k ∈ Finset.range r, (m.choose k : K) • N ^ k) =
          (∑ k ∈ Finset.range (m + 1), (m.choose k : K) • N ^ k) +
          (∑ k ∈ Finset.range (r - (m + 1)),
            (m.choose (m + 1 + k) : K) • N ^ (m + 1 + k)) := by
            rw [← Finset.sum_range_add, Nat.add_sub_of_le h']
      _ = ∑ k ∈ Finset.range (m + 1), (m.choose k : K) • N ^ k := by rw [htail, add_zero]

/-- At every natural parameter the explicit finite polynomial curve is
the natural power of `1+N`. -/
theorem nilpotentPowerCurve_nat (r : ℕ) (N : A) (hNr : N ^ r = 0) (m : ℕ) :
    nilpotentPowerCurve (K := K) r N (m : K) = (1 + N) ^ m := by
  unfold nilpotentPowerCurve
  simp_rw [← Nat.cast_choose_eq_descPochhammer_div K m]
  rw [one_add_pow_binomial (K := K)]
  exact sum_binomial_truncate N r m hNr

/-- The equality is

```lean
nilpotentPowerCurve (K := K) r N 0 = 1
```
-/
theorem nilpotentPowerCurve_zero (r : ℕ) (N : A)
    (hr : 0 < r) : nilpotentPowerCurve (K := K) r N 0 = 1 := by
  unfold nilpotentPowerCurve
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hr)]
  · simp
  · intro k hk hne
    simp [hne]

/-- The equality is

```lean
nilpotentPowerCurve (K := K) r N 1 = 1 + N
```
-/
theorem nilpotentPowerCurve_one (r : ℕ) (N : A)
    (hNr : N ^ r = 0) : nilpotentPowerCurve (K := K) r N 1 = 1 + N := by
  simpa using nilpotentPowerCurve_nat (K := K) r N hNr 1

end ReductiveGroups
