module

public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Tactic.Abel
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-! # Clearing row coordinates over a division ring

A pivot column of a left row space is a position occurring as a first nonzero coordinate.
Every vector has a unique representative modulo the row space with zeros at these pivots.
-/

@[expose] public section

namespace Counting

section Row

variable {ι K : Type*} [LinearOrder ι] [Zero K]

/-- A vector begins at column `a` if its entry there is nonzero and earlier entries vanish. -/
def RowBegins (x : ι → K) (a : ι) : Prop := x a ≠ 0 ∧ ∀ j < a, x j = 0

/-- The first nonzero column is unique. -/
theorem RowBegins.unique {x : ι → K} {a b : ι} (ha : RowBegins x a) (hb : RowBegins x b) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (ha.1 (hb.2 a h)).elim
  · exact h
  · exact (hb.1 (ha.2 b h)).elim

/-- A nonzero vector indexed by a finite linear order has a first nonzero entry. -/
theorem exists_rowBegins [Fintype ι] {x : ι → K} (hx : x ≠ 0) : ∃ a, RowBegins x a := by
  classical
  let S : Finset ι := Finset.univ.filter fun j => x j ≠ 0
  have hn : S.Nonempty := by
    by_contra h
    apply hx
    funext j
    by_contra hj
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  refine ⟨S.min' hn, (Finset.mem_filter.mp (Finset.min'_mem S hn)).2, fun j hj => ?_⟩
  by_contra h
  exact (not_le_of_gt hj) (Finset.min'_le S j (by simp [S, h]))

/-- The first nonzero column of a nonzero row. -/
noncomputable def rowLead [Fintype ι] (x : ι → K) (hx : x ≠ 0) : ι :=
  (exists_rowBegins hx).choose

/-- The leading column specifies the first nonzero entry. -/
theorem rowBegins_lead [Fintype ι] {x : ι → K} (hx : x ≠ 0) :
    RowBegins x (rowLead x hx) := (exists_rowBegins hx).choose_spec

end Row

variable {ι K : Type*} [LinearOrder ι] [DivisionRing K]

/-- A pivot of a row space is the leading column of some vector in that space. -/
def ColumnPivot (W : Submodule K (ι → K)) (a : ι) : Prop := ∃ x ∈ W, RowBegins x a

/-- The cleared vector represents the same coset and vanishes at all occupied columns. -/
def RowClearSpec (W : Submodule K (ι → K)) (x y : ι → K) : Prop :=
  x - y ∈ W ∧ ∀ j, ColumnPivot W j → y j = 0

/-- Two representatives with cleared pivot entries in the same coset coincide. -/
theorem clearSpec_unique [Fintype ι] {W : Submodule K (ι → K)} {x y z : ι → K}
    (hy : RowClearSpec W x y) (hz : RowClearSpec W x z) : y = z := by
  by_contra h
  have hd : y - z ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨j, hj⟩ := exists_rowBegins hd
  have hw : y - z ∈ W := by
    convert W.sub_mem hz.1 hy.1 using 1; abel
  have hp : ColumnPivot W j := ⟨y - z, hw, hj⟩
  exact hj.1 (by simp [Pi.sub_apply, hy.2 j hp, hz.2 j hp])

/-- Remove the pivot entries from left to right. -/
theorem exists_clearSpec [Fintype ι] (W : Submodule K (ι → K)) (x : ι → K) :
    ∃ y, RowClearSpec W x y := by
  classical
  have aux (S : Finset ι) :
      (∀ j ∈ S, ColumnPivot W j) → ∃ y, x - y ∈ W ∧ ∀ j ∈ S, y j = 0 := by
    refine Finset.induction_on_max S ?_ ?_
    · intro _
      exact ⟨x, by simp, by simp⟩
    · intro a s hbefore ih hp
      obtain ⟨u, hu, hu₀⟩ := ih fun j hj => hp j (Finset.mem_insert_of_mem hj)
      obtain ⟨v, hv, hv₀⟩ := hp a (Finset.mem_insert_self a s)
      let c := u a * (v a)⁻¹
      refine ⟨u - c • v, ?_, fun j hj => ?_⟩
      · convert W.add_mem hu (W.smul_mem c hv) using 1; abel
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [c, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀.1]
        · simp [Pi.smul_apply, smul_eq_mul, hu₀ j hj, hv₀.2 j (hbefore j hj)]
  obtain ⟨y, hy, hzero⟩ := aux (Finset.univ.filter (ColumnPivot W))
    (fun j hj => (Finset.mem_filter.mp hj).2)
  exact ⟨y, hy, fun j hj => hzero j (by simp [hj])⟩

/-- The projection onto the complement obtained by clearing the occupied coordinates. -/
noncomputable def clearRow [Fintype ι] (W : Submodule K (ι → K)) (x : ι → K) : ι → K :=
  (exists_clearSpec W x).choose

/-- The projection has the defining properties of the cleared row. -/
theorem clearRow_spec [Fintype ι] (W : Submodule K (ι → K)) (x : ι → K) :
    RowClearSpec W x (clearRow W x) := (exists_clearSpec W x).choose_spec

/-- A cleared row is zero precisely when its source belongs to the row space. -/
theorem clearRow_eq_zero_iff [Fintype ι] {W : Submodule K (ι → K)} {x : ι → K} :
    clearRow W x = 0 ↔ x ∈ W := by
  constructor
  · intro h
    simpa [h] using (clearRow_spec W x).1
  · intro hx
    exact clearSpec_unique (clearRow_spec W x) ⟨by simpa using hx, fun _ _ => rfl⟩

/-- Clearing is a left-linear map on rows. -/
noncomputable def clearRowLinear [Fintype ι] (W : Submodule K (ι → K)) : (ι → K) →ₗ[K] (ι → K) where
  toFun := clearRow W
  map_add' x y := by
    apply clearSpec_unique (clearRow_spec W (x + y))
    refine ⟨?_, fun j hj => ?_⟩
    · convert W.add_mem (clearRow_spec W x).1 (clearRow_spec W y).1 using 1; abel
    · simp [(clearRow_spec W x).2 j hj, (clearRow_spec W y).2 j hj]
  map_smul' c x := by
    apply clearSpec_unique (clearRow_spec W (c • x))
    refine ⟨?_, fun j hj => ?_⟩
    · rw [RingHom.id_apply, ← smul_sub]
      exact W.smul_mem c (clearRow_spec W x).1
    · simp [(clearRow_spec W x).2 j hj]

end Counting
