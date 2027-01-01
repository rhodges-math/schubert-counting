module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# The square system: column versions and update rows

A *column system* `C : ColSystem n G` records `n` columns with initial supports `I_j`
(`supp0 j`) and `G` column operations, applied in product order: step `g` replaces column `p g` by
`old - y_g · src`, where `old` and `src` are the current versions of the columns `p g` and
`c g ≠ p g` (the inverse shear `I - E_{c p}(y_g)` acting on the right).

* `colSupp t j`: the support of the current version of column `j` after `t` steps; an added
  version lives on the union of the two supports.
* `Ver = Fin n ⊕ Fin G`: the initial version of a column, or the version made at a step;
  `hold t j` is the current version of column `j` after `t` steps, `vsupp` its support.
* Variable coordinates `Var = InitIdx ⊕ NewIdx`: the initial coordinates `(j, i)`, `i ∈ I_j`, and
  the added coordinates `(g, i)`, `i` in the support of the version made at step `g`.
* `sq X y jr jc`: the square `H`. Its rows are the anchor rows (the anchor matched with the initial
  coordinate `w` reads row `jr w` of `X` times the final version of column `jc w`) followed by the
  update rows `s_new - s_old + y_g s_src = 0` (one per added coordinate). Its columns
  are the variable coordinates. `obs X er ec`: the observation matrix `E` (all positions).
* `state s t j i`: the entry `i` of column `j` after `t` steps, starting from the initial
  coordinates `s`; `solVec s`: all versions as functions of `s`.
* `sq_mulVec_solVec`: `H` applied to the versions of `s` is the anchor rows of `X S T` on top of
  zeros (`T` the product of the steps), and `obs_mulVec_solVec`: `E` applied to them is `X S T`.
-/

@[expose] public section

namespace Counting

open Matrix Finset

/-- **A column system**: initial supports and the column operations of the square system. -/
structure ColSystem (n G : ℕ) where
  /-- The initial support `I_j` of column `j`. -/
  supp0 : Fin n → Finset (Fin n)
  /-- The column updated at step `g`. -/
  p : Fin G → Fin n
  /-- The column supplying the multiple at step `g`. -/
  c : Fin G → Fin n
  p_ne : ∀ g, p g ≠ c g

namespace ColSystem

variable {n G : ℕ} (C : ColSystem n G)

/-- The support of the current version of column `j` after `t` steps. -/
def colSupp : ℕ → Fin n → Finset (Fin n)
  | 0, j => C.supp0 j
  | t + 1, j =>
    if h : t < G then (if j = C.p ⟨t, h⟩ then colSupp t j ∪ colSupp t (C.c ⟨t, h⟩)
      else colSupp t j) else colSupp t j

/-- Versions of columns: the initial version of a column, or the version made at a step. -/
abbrev Ver (n G : ℕ) : Type := Fin n ⊕ Fin G

/-- The current version of column `j` after `t` steps. -/
def hold : ℕ → Fin n → Ver n G
  | 0, j => .inl j
  | t + 1, j =>
    if h : t < G then (if j = C.p ⟨t, h⟩ then .inr ⟨t, h⟩ else hold t j) else hold t j

/-- The support of a version. -/
def vsupp : Ver n G → Finset (Fin n)
  | .inl j => C.supp0 j
  | .inr g => C.colSupp (g + 1) (C.p g)

/-- The initial coordinates `(j, i)`, `i ∈ I_j`. -/
abbrev InitIdx : Type := {x : Fin n × Fin n // x.2 ∈ C.supp0 x.1}

/-- The new coordinates `(g, i)`, `i` in the support of the version made at step `g`. -/
abbrev NewIdx : Type := {x : Fin G × Fin n // x.2 ∈ C.vsupp (.inr x.1)}

/-- The version of a variable coordinate. -/
def verOf : C.InitIdx ⊕ C.NewIdx → Ver n G
  | .inl x => .inl x.1.1
  | .inr x => .inr x.1.1

/-- The row of a variable coordinate. -/
def rowOf : C.InitIdx ⊕ C.NewIdx → Fin n
  | .inl x => x.1.2
  | .inr x => x.1.2

/-- A variable coordinate is determined by its version and row. -/
theorem coord_injective :
    Function.Injective fun v : C.InitIdx ⊕ C.NewIdx => (C.verOf v, C.rowOf v) := by
  rintro (x | x) (x' | x') h <;> simp only [verOf, rowOf, Prod.mk.injEq, reduceCtorEq,
    false_and, Sum.inl.injEq, Sum.inr.injEq] at h
  · exact congrArg _ (Subtype.ext (Prod.ext h.1 h.2))
  · exact congrArg _ (Subtype.ext (Prod.ext h.1 h.2))

/-- The coordinates lie in the supports of their versions. -/
theorem rowOf_mem (v : C.InitIdx ⊕ C.NewIdx) : C.rowOf v ∈ C.vsupp (C.verOf v) := by
  rcases v with x | x
  · exact x.2
  · exact x.2

variable {Q : Type*} [Ring Q]

/-- The entry `i` of a version `V` in a vector of variables `x` (`0` outside the support: the
coordinate inclusions into larger supports). -/
def val (x : C.InitIdx ⊕ C.NewIdx → Q) (V : Ver n G) (i : Fin n) : Q :=
  ∑ v, if (C.verOf v, C.rowOf v) = (V, i) then x v else 0

/-- The entry of a coordinate's own version at its row is the coordinate. -/
theorem val_coord (x : C.InitIdx ⊕ C.NewIdx → Q) (v : C.InitIdx ⊕ C.NewIdx) :
    C.val x (C.verOf v) (C.rowOf v) = x v := by
  rw [val, Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    rw [ite_eq_right]
    exact fun h => hb (C.coord_injective h)
  · simp

/-- Positions that are not coordinates have entry `0`. -/
theorem val_eq_zero (x : C.InitIdx ⊕ C.NewIdx → Q) {V : Ver n G} {i : Fin n}
    (h : ∀ v, (C.verOf v, C.rowOf v) ≠ (V, i)) : C.val x V i = 0 :=
  Finset.sum_eq_zero fun v _ => ite_eq_right (h v)

/-- Sums over the coordinates of one version. -/
theorem sum_ver (x : C.InitIdx ⊕ C.NewIdx → Q) (V : Ver n G) (F : Fin n → Q → Q)
    (hF : ∀ i, F i 0 = 0) :
    ∑ v, (if C.verOf v = V then F (C.rowOf v) (x v) else 0) = ∑ i, F i (C.val x V i) := by
  classical
  have h := Fintype.sum_of_injective (fun v => (C.verOf v, C.rowOf v)) C.coord_injective
    (fun v => if C.verOf v = V then F (C.rowOf v) (x v) else 0)
    (fun p : Ver n G × Fin n => if p.1 = V then F p.2 (C.val x p.1 p.2) else 0) ?_ ?_
  · rw [h, Fintype.sum_prod_type]
    simp
  · rintro ⟨V', i⟩ hn
    simp only
    split_ifs
    · rw [C.val_eq_zero x fun v hv => hn ⟨v, hv⟩, hF]
    · rfl
  · intro v
    simp only [C.val_coord]

/-- A holder after `t` steps is the initial version of its column or the version made at an
earlier step updating that column. -/
theorem hold_spec (t : ℕ) (j : Fin n) :
    C.hold t j = .inl j ∨ ∃ g : Fin G, (g : ℕ) < t ∧ C.p g = j ∧ C.hold t j = .inr g := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    simp only [hold]
    split_ifs with h1 h2
    · exact Or.inr ⟨⟨t, h1⟩, Nat.lt_succ_self t, h2.symm, rfl⟩
    · rcases ih with h | ⟨g, hg, hp, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨g, Nat.lt_succ_of_lt hg, hp, he⟩
    · rcases ih with h | ⟨g, hg, hp, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨g, Nat.lt_succ_of_lt hg, hp, he⟩

/-- Distinct columns have distinct holders. -/
theorem hold_injective (t : ℕ) : Function.Injective (C.hold t) := by
  intro j j' h
  rcases C.hold_spec t j with h1 | ⟨g, -, hp, h1⟩ <;>
    rcases C.hold_spec t j' with h2 | ⟨g', -, hp', h2⟩
  · rw [h1, h2] at h; exact Sum.inl_injective h
  · rw [h1, h2] at h; cases h
  · rw [h1, h2] at h; cases h
  · rw [h1, h2] at h; cases h; rw [← hp, ← hp']

variable {Q : Type*} [Ring Q]

/-- The entry `i` of column `j` after `t` steps, from the initial coordinates `s`: step `g`
replaces column `p g` by `old - y_g · src`. -/
def state (y : Fin G → Q) (s : C.InitIdx → Q) : ℕ → Fin n → Fin n → Q
  | 0, j, i => if h : i ∈ C.supp0 j then s ⟨(j, i), h⟩ else 0
  | t + 1, j, i =>
    if h : t < G then (if j = C.p ⟨t, h⟩ then
      state y s t j i - y ⟨t, h⟩ * state y s t (C.c ⟨t, h⟩) i else state y s t j i)
    else state y s t j i

/-- Entries outside the support vanish. -/
theorem state_eq_zero (y : Fin G → Q) (s : C.InitIdx → Q) {t : ℕ} {j i : Fin n}
    (h : i ∉ C.colSupp t j) : C.state y s t j i = 0 := by
  induction t generalizing j with
  | zero => simp only [state, colSupp] at h ⊢; rw [dite_eq_right h]
  | succ t ih =>
    simp only [state, colSupp] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · rw [Finset.mem_union, not_or] at h
      rw [ih h.1, ih h.2, mul_zero, sub_zero]
    · exact ih h
    · exact ih h

/-- **The versions as functions of the initial coordinates**: initial coordinates `s`, and the
version made at step `g` is column `p g` after `g + 1` steps. -/
def solVec (y : Fin G → Q) (s : C.InitIdx → Q) : C.InitIdx ⊕ C.NewIdx → Q
  | .inl x => s x
  | .inr x => C.state y s (x.1.1 + 1) (C.p x.1.1) x.1.2

/-- A version has entry `0` at a row outside its support. -/
theorem val_of_not_mem (x : C.InitIdx ⊕ C.NewIdx → Q) {V : Ver n G} {i : Fin n}
    (hi : i ∉ C.vsupp V) : C.val x V i = 0 :=
  C.val_eq_zero x fun v hv => hi (by
    have := C.rowOf_mem v; rw [Prod.mk.injEq] at hv; rw [← hv.1, ← hv.2]; exact this)

/-- The entries of an initial version of the solution. -/
theorem val_solVec_inl (y : Fin G → Q) (s : C.InitIdx → Q) (j i : Fin n) :
    C.val (C.solVec y s) (.inl j) i = C.state y s 0 j i := by
  by_cases hi : i ∈ C.supp0 j
  · have := C.val_coord (C.solVec y s) (.inl ⟨(j, i), hi⟩)
    simp only [verOf, rowOf, solVec] at this
    rw [this, state, dite_eq_left hi]
  · rw [C.val_of_not_mem _ hi, state, dite_eq_right hi]

/-- The entries of an added version of the solution. -/
theorem val_solVec_inr (y : Fin G → Q) (s : C.InitIdx → Q) (g : Fin G) (i : Fin n) :
    C.val (C.solVec y s) (.inr g) i = C.state y s (g + 1) (C.p g) i := by
  by_cases hi : i ∈ C.vsupp (.inr g)
  · have := C.val_coord (C.solVec y s) (.inr ⟨(g, i), hi⟩)
    simp only [verOf, rowOf, solVec] at this
    rw [this]
  · rw [C.val_of_not_mem _ hi, C.state_eq_zero y s hi]

/-- The entries of the holder after `t ≤ G` steps are the entries of the column. -/
theorem val_solVec_hold (y : Fin G → Q) (s : C.InitIdx → Q) {t : ℕ} (ht : t ≤ G)
    (j i : Fin n) : C.val (C.solVec y s) (C.hold t j) i = C.state y s t j i := by
  induction t generalizing j with
  | zero => exact C.val_solVec_inl y s j i
  | succ t ih =>
    have h1 : t < G := ht
    simp only [hold, h1, ↓reduceDIte]
    split_ifs with h2
    · rw [C.val_solVec_inr, h2]
    · rw [ih (Nat.le_of_lt h1), state, dite_eq_left h1, ite_eq_right h2]

end ColSystem

end Counting
