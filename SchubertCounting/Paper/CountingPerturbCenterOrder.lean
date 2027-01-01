module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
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
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.UniformSpace.CompleteSeparated
public import Mathlib.Topology.WithTopology

/-! # Orders of power series and substitution (for the formal inverse)

The degree recursion of the formal inverse rests on one estimate. Write `OrdGe k f` when the Taylor
coefficients of `f` of total degree below `k` vanish. If `a` and `a'` are lists of series without
constant term that agree below degree `k`, and `N` has no terms of degree below `2`, then
`N(a)` and `N(a')` agree below degree `k + 1` (`ordGe_subst_sub`): a monomial of degree `d ≥ 2`
changes by a term of order at least `k + d - 1`.

* `OrdGe k f` and its closure properties (`OrdGe.add`, `OrdGe.mul`, `ordGe_prod_pow`, …).
* `ordGe_pow_sub_pow`, `ordGe_prod_sub`: differences of powers and of monomials.
* `ordGe_subst_sub`: the estimate above.
-/

@[expose] public section

namespace Counting

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- A power series *has order at least `k`*: its Taylor coefficients of total degree below `k`
vanish. -/
def OrdGe (k : ℕ) (f : MvPowerSeries σ R) : Prop :=
  ∀ μ : σ →₀ ℕ, μ.degree < k → coeff μ f = 0

/-- `OrdGe k f` means that the order of `f` is at least `k`. -/
theorem ordGe_iff {k : ℕ} {f : MvPowerSeries σ R} : OrdGe k f ↔ (k : ℕ∞) ≤ f.order :=
  ⟨fun h => nat_le_order h, fun h μ hμ =>
    coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hμ) h)⟩

/-- Order at least `k` implies order at least `j ≤ k`. -/
theorem OrdGe.mono {j k : ℕ} {f : MvPowerSeries σ R} (h : j ≤ k) (hf : OrdGe k f) :
    OrdGe j f := fun μ hμ => hf μ (lt_of_lt_of_le hμ h)

/-- Every series has order at least `0`. -/
theorem ordGe_zero_left (f : MvPowerSeries σ R) : OrdGe 0 f := fun _ hμ =>
  absurd hμ (Nat.not_lt_zero _)

/-- The zero series has every order. -/
theorem ordGe_zero (k : ℕ) : OrdGe k (0 : MvPowerSeries σ R) := fun μ _ => by
  rw [map_zero]

/-- Order at least `k` is preserved by sums. -/
theorem OrdGe.add {k : ℕ} {f g : MvPowerSeries σ R} (hf : OrdGe k f) (hg : OrdGe k g) :
    OrdGe k (f + g) := fun μ hμ => by rw [map_add, hf μ hμ, hg μ hμ, add_zero]

/-- Order at least `k` is preserved by negation. -/
theorem OrdGe.neg {k : ℕ} {f : MvPowerSeries σ R} (hf : OrdGe k f) : OrdGe k (-f) :=
  fun μ hμ => by rw [map_neg, hf μ hμ, neg_zero]

/-- Order at least `k` is preserved by differences. -/
theorem OrdGe.sub {k : ℕ} {f g : MvPowerSeries σ R} (hf : OrdGe k f) (hg : OrdGe k g) :
    OrdGe k (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Order at least `k` is preserved by finite sums. -/
theorem ordGe_sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → MvPowerSeries σ R}
    (hf : ∀ i ∈ s, OrdGe k (f i)) : OrdGe k (∑ i ∈ s, f i) := fun μ hμ => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi μ hμ

/-- Orders add under multiplication. -/
theorem OrdGe.mul {j k : ℕ} {f g : MvPowerSeries σ R} (hf : OrdGe j f) (hg : OrdGe k g) :
    OrdGe (j + k) (f * g) := by
  rw [ordGe_iff] at *
  calc ((j + k : ℕ) : ℕ∞) = (j : ℕ∞) + k := by push_cast; rfl
    _ ≤ f.order + g.order := add_le_add hf hg
    _ ≤ (f * g).order := le_order_mul

/-- A series has order at least `1` exactly when its constant coefficient vanishes. -/
theorem ordGe_one_iff {f : MvPowerSeries σ R} : OrdGe 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact h 0 (by simp)
  · intro h μ hμ
    have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).mp (by omega)
    rw [this, coeff_zero_eq_constantCoeff_apply, h]

/-- The `n`-th power of a series of order at least `k` has order at least `n k`. -/
theorem OrdGe.pow {k : ℕ} {f : MvPowerSeries σ R} (hf : OrdGe k f) (n : ℕ) :
    OrdGe (n * k) (f ^ n) := by
  induction n with
  | zero => simpa using ordGe_zero_left (1 : MvPowerSeries σ R)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

/-- If `a` and `a'` have no constant term and `a - a'` has order at least `k`, then
`a^(n+1) - a'^(n+1)` has order at least `k + n`. -/
theorem ordGe_pow_sub_pow {k : ℕ} {a a' : MvPowerSeries σ R} (ha : OrdGe 1 a)
    (ha' : OrdGe 1 a') (hd : OrdGe k (a - a')) (n : ℕ) :
    OrdGe (k + n) (a ^ (n + 1) - a' ^ (n + 1)) := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    have e : a ^ (n + 1 + 1) - a' ^ (n + 1 + 1) =
        a * (a ^ (n + 1) - a' ^ (n + 1)) + (a - a') * a' ^ (n + 1) := by ring
    rw [e]
    refine (OrdGe.mono ?_ (ha.mul ih)).add (OrdGe.mono ?_ (hd.mul (ha'.pow (n + 1))))
    · omega
    · omega

/-- A product of powers of series without constant term has order at least the total
exponent. -/
theorem ordGe_prod_pow {ι : Type*} (s : Finset ι) (e : ι → ℕ) {a : ι → MvPowerSeries σ R}
    (ha : ∀ i, OrdGe 1 (a i)) : OrdGe (∑ i ∈ s, e i) (∏ i ∈ s, a i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordGe_zero_left (1 : MvPowerSeries σ R)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    simpa using ((ha i).pow (e i)).mul ih

/-- Changing the factors of a product of powers by terms of order at least `k` changes the
product by a term of order at least `k + d - 1`, `d` the total exponent. -/
theorem ordGe_prod_sub {ι : Type*} (s : Finset ι) (e : ι → ℕ) {k : ℕ}
    {a a' : ι → MvPowerSeries σ R} (ha : ∀ i, OrdGe 1 (a i)) (ha' : ∀ i, OrdGe 1 (a' i))
    (hd : ∀ i, OrdGe k (a i - a' i)) :
    OrdGe (k + ∑ i ∈ s, e i - 1) (∏ i ∈ s, a i ^ e i - ∏ i ∈ s, a' i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordGe_zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    have e' : a i ^ e i * ∏ j ∈ s, a j ^ e j - a' i ^ e i * ∏ j ∈ s, a' j ^ e j =
        (a i ^ e i - a' i ^ e i) * ∏ j ∈ s, a j ^ e j +
          a' i ^ e i * (∏ j ∈ s, a j ^ e j - ∏ j ∈ s, a' j ^ e j) := by ring
    rw [e']
    have h2 : OrdGe (k + (e i + ∑ j ∈ s, e j) - 1)
        (a' i ^ e i * (∏ j ∈ s, a j ^ e j - ∏ j ∈ s, a' j ^ e j)) :=
      (((ha' i).pow (e i)).mul ih).mono (by omega)
    have h1 : OrdGe (k + (e i + ∑ j ∈ s, e j) - 1)
        ((a i ^ e i - a' i ^ e i) * ∏ j ∈ s, a j ^ e j) := by
      rcases Nat.eq_zero_or_pos (e i) with h0 | hpos
      · rw [h0, pow_zero, pow_zero, sub_self, zero_mul]; exact ordGe_zero _
      · obtain ⟨n, hn⟩ : ∃ n, e i = n + 1 := ⟨e i - 1, by omega⟩
        have h1 := (ordGe_pow_sub_pow (ha i) (ha' i) (hd i) n).mul (ordGe_prod_pow s e ha)
        rw [← hn] at h1
        exact h1.mono (by omega)
    exact h1.add h2

variable {τ : Type*} [Finite σ]

/-- **The contraction estimate.** If `a`, `a'` have no constant terms and agree below degree `k`,
and `N` has no terms of degree below `2`, then `N(a)` and `N(a')` agree below degree `k + 1`. -/
theorem ordGe_subst_sub {k : ℕ} {a a' : σ → MvPowerSeries τ R} (ha : ∀ i, OrdGe 1 (a i))
    (ha' : ∀ i, OrdGe 1 (a' i)) (hd : ∀ i, OrdGe k (a i - a' i)) {N : MvPowerSeries σ R}
    (hN : OrdGe 2 N) : OrdGe (k + 1) (N.subst a - N.subst a') := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero fun i => ordGe_one_iff.mp (ha i)
  have hs' : HasSubst a' := hasSubst_of_constantCoeff_zero fun i => ordGe_one_iff.mp (ha' i)
  intro μ hμ
  rw [map_sub, coeff_subst hs, coeff_subst hs',
    ← finsum_sub_distrib (coeff_subst_finite hs N μ) (coeff_subst_finite hs' N μ)]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [← smul_sub]
  by_cases hNd : coeff d N = 0
  · rw [hNd, zero_smul]
  have hdeg : 2 ≤ d.degree := by
    by_contra h
    exact hNd (hN d (by omega))
  rw [← map_sub]
  have key := ordGe_prod_sub d.support (fun i => d i) ha ha' hd
  rw [← Finsupp.degree_apply] at key
  have hz : coeff μ ((d.prod fun s e => a s ^ e) - d.prod fun s e => a' s ^ e) = 0 :=
    key μ (by omega)
  rw [hz, smul_zero]

end Counting
