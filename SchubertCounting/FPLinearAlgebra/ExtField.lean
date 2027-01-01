module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Coordinates in an algebra with a power basis

Let `L` be an algebra over `F₀` with a basis `B` of the powers `1, θ, …, θ^(e-1)` and the relation
`θ^e = -(c₀ + c₁ θ + ⋯ + c_{e-1} θ^(e-1))` (the finite fields `𝔽_p[X]/(q)` for a monic `q`).
Elements are written by their coordinates (`FPLinearAlgebra.crd`). This file gives the formulas
used to compute on coordinates:
* `FPLinearAlgebra.crd_mul`: the coordinates of a product, through the coordinates of the powers
  `θ^k`, `k < 2e`;
* `FPLinearAlgebra.crd_pow_succ`: the recursion for the coordinates of `θ^k`;
* `FPLinearAlgebra.mul_combo_of_solves`, `FPLinearAlgebra.solves_of_mul_eq_one`: the inverse
  of `a` is given by the solutions of the linear system of multiplication by `a` with right
  side the coordinates of `1`.
-/

@[expose] public section

namespace FPLinearAlgebra

open Finset

variable {F₀ L : Type*} [CommRing F₀] [CommRing L] [Algebra F₀ L] {e : ℕ}
  (B : Module.Basis (Fin e) F₀ L)

/-- Coordinate `l` of `a` in the basis `B` (`0` for `l ≥ e`). -/
noncomputable def crd (a : L) (l : ℕ) : F₀ := if h : l < e then B.repr a ⟨l, h⟩ else 0

/-- The element with coordinates `x 0, …, x (e - 1)` in the powers of `θ`. -/
def combo (θ : L) (e : ℕ) (x : ℕ → F₀) : L := ∑ i ∈ range e, x i • θ ^ i

variable {B}

/-- Coordinates of a sum. -/
theorem crd_add (a b : L) (l : ℕ) : crd B (a + b) l = crd B a l + crd B b l := by
  unfold crd; split_ifs <;> simp

/-- Coordinates of a difference. -/
theorem crd_sub (a b : L) (l : ℕ) : crd B (a - b) l = crd B a l - crd B b l := by
  unfold crd; split_ifs <;> simp

/-- Coordinates of a scalar multiple. -/
theorem crd_smul (c : F₀) (a : L) (l : ℕ) : crd B (c • a) l = c * crd B a l := by
  unfold crd; split_ifs <;> simp

/-- Coordinates of a finite sum. -/
theorem crd_sum {ι : Type*} (s : Finset ι) (f : ι → L) (l : ℕ) :
    crd B (∑ i ∈ s, f i) l = ∑ i ∈ s, crd B (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold crd; split_ifs <;> simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, crd_add, ih]

variable {θ : L} (hB : ∀ i : Fin e, B i = θ ^ (i : ℕ))
include hB

/-- A combination of powers in the basis range. -/
theorem combo_eq (x : ℕ → F₀) : combo θ e x = ∑ i : Fin e, x i • B i := by
  rw [combo, ← Fin.sum_univ_eq_sum_range (fun i => x i • θ ^ i)]
  simp only [hB]

/-- **The coordinates of a combination** are its coefficients. -/
theorem crd_combo (x : ℕ → F₀) {l : ℕ} (hl : l < e) : crd B (combo θ e x) l = x l := by
  rw [crd, dite_eq_left hl, combo_eq hB, B.repr_sum_self]

/-- Every element is the combination of its coordinates. -/
theorem eq_combo_crd (a : L) : a = combo θ e (crd B a) := by
  rw [combo_eq hB]
  conv_lhs => rw [← B.sum_repr a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crd, dite_eq_left i.isLt]

/-- Elements with the same coordinates are equal. -/
theorem crd_ext {a b : L} (h : ∀ l < e, crd B a l = crd B b l) : a = b := by
  rw [eq_combo_crd hB a, eq_combo_crd hB b]
  unfold combo
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

/-- The coordinates of a power `θ^m`, `m < e`. -/
theorem crd_pow_lt {m : ℕ} (hm : m < e) (l : ℕ) : crd B (θ ^ m) l = if l = m then 1 else 0 := by
  have hθ : θ ^ m = combo θ e fun i => if i = m then (1 : F₀) else 0 := by
    unfold combo
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi])
      (fun h => absurd (Finset.mem_range.mpr hm) h)]
    simp
  rcases Nat.lt_or_ge l e with hl | hl
  · rw [hθ, crd_combo hB _ hl]
  · rw [crd, dite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The coordinates of a product.** -/
theorem crd_mul (a b : L) (l : ℕ) :
    crd B (a * b) l =
      ∑ i ∈ range e, ∑ j ∈ range e, crd B a i * crd B b j * crd B (θ ^ (i + j)) l := by
  conv_lhs => rw [eq_combo_crd hB a, eq_combo_crd hB b]
  unfold combo
  rw [Finset.sum_mul_sum, crd_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, ← pow_add, crd_smul]

/-- The coordinates of `a θ^j`, `j < e`. -/
theorem crd_mul_pow (a : L) {j : ℕ} (hj : j < e) (l : ℕ) :
    crd B (a * θ ^ j) l = ∑ i ∈ range e, crd B a i * crd B (θ ^ (i + j)) l := by
  rw [crd_mul hB]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [crd_pow_lt hB hj, ite_eq_left rfl, mul_one]
  · intro k _ hk
    rw [crd_pow_lt hB hj, ite_eq_right hk, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-- **The recursion for the coordinates of the powers of `θ`**, from
`θ^e = -(c₀ + ⋯ + c_{e-1} θ^(e-1))`. -/
theorem crd_pow_succ (he : 0 < e) {c : ℕ → F₀} (hrel : θ ^ e = -combo θ e c) (k : ℕ) {l : ℕ}
    (hl : l < e) : crd B (θ ^ (k + 1)) l =
      (if l = 0 then 0 else crd B (θ ^ k) (l - 1)) - crd B (θ ^ k) (e - 1) * c l := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have h1 : θ ^ (k + 1) = ∑ i ∈ range (e' + 1), crd B (θ ^ k) i • θ ^ (i + 1) := by
    conv_lhs => rw [pow_succ', eq_combo_crd hB (θ ^ k)]
    rw [combo, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, pow_succ']
  have hk : θ ^ (k + 1) = ∑ i ∈ range e', crd B (θ ^ k) i • θ ^ (i + 1) -
      crd B (θ ^ k) e' • combo θ (e' + 1) c := by
    rw [h1, Finset.sum_range_succ, hrel, smul_neg, sub_eq_add_neg]
  rw [hk, crd_sub, crd_smul, crd_combo hB c hl, crd_sum]
  congr 1
  have hpow : ∀ i ∈ range e', crd B (crd B (θ ^ k) i • θ ^ (i + 1)) l =
      crd B (θ ^ k) i * (if l = i + 1 then 1 else 0) := fun i hi => by
    rw [crd_smul, crd_pow_lt hB (m := i + 1) (by have := Finset.mem_range.mp hi; omega) l]
  rw [Finset.sum_congr rfl hpow]
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · subst h0
    simp
  · rw [ite_eq_right (by omega), Finset.sum_eq_single (l - 1)]
    · rw [ite_eq_left (by omega), mul_one]
    · intro i _ hi
      rw [ite_eq_right (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The coordinates of `1` (for `e > 0`). -/
theorem crd_one (he : 0 < e) (l : ℕ) : crd B (1 : L) l = if l = 0 then 1 else 0 := by
  rw [← pow_zero θ, crd_pow_lt hB he]

/-- **A solution of the system of multiplication by `a` with right side the coordinates of `1`
gives an inverse of `a`.** -/
theorem mul_combo_of_solves (he : 0 < e) (a : L) {x : ℕ → F₀}
    (hx : ∀ l < e, ∑ j ∈ range e, crd B (a * θ ^ j) l * x j = if l = 0 then 1 else 0) :
    a * combo θ e x = 1 := by
  refine crd_ext hB fun l hl => ?_
  rw [crd_one hB he, ← hx l hl, combo, Finset.mul_sum, crd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, crd_smul, mul_comm]

/-- **The coordinates of an inverse of `a` solve the system.** -/
theorem solves_of_mul_eq_one (he : 0 < e) {a b : L} (hab : a * b = 1) :
    ∀ l < e, ∑ j ∈ range e, crd B (a * θ ^ j) l * crd B b j = if l = 0 then 1 else 0 := by
  intro l _
  rw [← crd_one hB he, ← hab]
  conv_rhs => rw [eq_combo_crd hB b]
  rw [combo, Finset.mul_sum, crd_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, crd_smul, mul_comm]

end FPLinearAlgebra
