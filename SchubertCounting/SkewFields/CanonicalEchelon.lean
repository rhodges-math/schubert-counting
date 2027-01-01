module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.Module.Pi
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
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-! # Echelon bases over a field

The linear algebra of the algorithms on linear representations is Gaussian elimination over
a field `K` with explicit field operations. Vectors are functions `Fin m → K`. An echelon basis is a
list of entries `(p, b, u)`: a pivot `p`, a vector `b` with `b p = 1` vanishing at the pivots of all
earlier entries, and a tag `u` in a `K`-module `T` that records how `b` was obtained.

`SkewFields.Echelon.reduce E v` subtracts from `v` the multiples of the entries of `E` in order,
treating the tag alongside. The result vanishes at every pivot, it differs from `v` by an element
of the span of `E`, and it is zero exactly when `v` lies in that span
(`SkewFields.Echelon.reduce_eq_zero_iff`). When every tag maps to its vector under a linear map
`L : T →ₗ[K] (Fin m → K)`, the tags of the reduction express the subtracted combination, which
yields coordinates (`SkewFields.Echelon.eq_L_neg_reduce`).
-/

@[expose] public section

namespace SkewFields

namespace Echelon

variable {K : Type*} [Field K] {m : ℕ} {T : Type*} [AddCommGroup T] [Module K T]

/-- An entry of an echelon basis: a pivot, a vector and a tag. -/
abbrev Entry (K : Type*) (m : ℕ) (T : Type*) := Fin m × (Fin m → K) × T

/-- One elimination step: subtract the multiple of an entry that clears its pivot. -/
def step (v : (Fin m → K) × T) (e : Entry K m T) : (Fin m → K) × T :=
  (v.1 - v.1 e.1 • e.2.1, v.2 - v.1 e.1 • e.2.2)

/-- Reduction of a tagged vector by the entries of a list, in order. -/
def reduce (E : List (Entry K m T)) (v : (Fin m → K) × T) : (Fin m → K) × T :=
  E.foldl step v

/-- The span of the vectors of the entries. -/
def spanE (E : List (Entry K m T)) : Submodule K (Fin m → K) :=
  Submodule.span K {x | ∃ e ∈ E, e.2.1 = x}

/-- Echelon lists: each new vector has value one at its pivot and vanishes at earlier pivots. -/
inductive IsEch : List (Entry K m T) → Prop
  | nil : IsEch []
  | snoc {E : List (Entry K m T)} {p : Fin m} {b : Fin m → K} {u : T} :
      IsEch E → b p = 1 → (∀ e ∈ E, b e.1 = 0) → IsEch (E ++ [(p, b, u)])

/-- Reducing by the empty list does nothing. -/
@[simp] theorem reduce_nil (v : (Fin m → K) × T) : reduce ([] : List (Entry K m T)) v = v := rfl

/-- Reducing by `E ++ [e]` reduces by `E` and then by `e`. -/
theorem reduce_snoc (E : List (Entry K m T)) (e : Entry K m T) (v : (Fin m → K) × T) :
    reduce (E ++ [e]) v = step (reduce E v) e := by
  simp [reduce, List.foldl_append]

omit [AddCommGroup T] [Module K T] in
/-- The empty list spans the zero subspace. -/
@[simp] theorem spanE_nil : spanE ([] : List (Entry K m T)) = ⊥ := by
  simp [spanE]

omit [AddCommGroup T] [Module K T] in
/-- The span of `E ++ [e]` is the span of `E` joined with the line of `e`. -/
theorem spanE_snoc (E : List (Entry K m T)) (e : Entry K m T) :
    spanE (E ++ [e]) = spanE E ⊔ K ∙ e.2.1 := by
  have h : {x | ∃ f ∈ E ++ [e], f.2.1 = x} = {x | ∃ f ∈ E, f.2.1 = x} ∪ {e.2.1} := by
    ext x
    simp only [List.mem_append, List.mem_singleton, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hf | rfl, rfl⟩
      · exact Or.inl ⟨f, hf, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨f, hf, rfl⟩ | rfl)
      · exact ⟨f, Or.inl hf, rfl⟩
      · exact ⟨e, Or.inr rfl, rfl⟩
  rw [spanE, spanE, h, Submodule.span_union]

omit [AddCommGroup T] [Module K T] in
/-- Appending an entry enlarges the span. -/
theorem spanE_mono_snoc (E : List (Entry K m T)) (e : Entry K m T) :
    spanE E ≤ spanE (E ++ [e]) := by
  rw [spanE_snoc]; exact le_sup_left

/-- The reduction differs from the vector by an element of the span. -/
theorem sub_reduce_mem (E : List (Entry K m T)) (v : (Fin m → K) × T) :
    v.1 - (reduce E v).1 ∈ spanE E := by
  induction E using List.reverseRecOn with
  | nil => simp
  | append_singleton E e ih =>
    rw [reduce_snoc, step]
    dsimp only
    have h : v.1 - ((reduce E v).1 - (reduce E v).1 e.1 • e.2.1) =
        (v.1 - (reduce E v).1) + (reduce E v).1 e.1 • e.2.1 := by abel
    have he : e.2.1 ∈ spanE (E ++ [e]) := by
      rw [spanE_snoc]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    rw [h]
    exact Submodule.add_mem _ (spanE_mono_snoc E e ih) (Submodule.smul_mem _ _ he)

/-- The reduction vanishes at every pivot. -/
theorem reduce_pivot {E : List (Entry K m T)} (hE : IsEch E) (v : (Fin m → K) × T) :
    ∀ e ∈ E, (reduce E v).1 e.1 = 0 := by
  induction hE with
  | nil => simp
  | @snoc E p b u hE hp h0 ih =>
    intro e he
    rw [reduce_snoc, step]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases List.mem_append.1 he with he | he
    · rw [ih e he, h0 e he]; simp
    · rw [List.mem_singleton.1 he]; simp [hp]

omit [AddCommGroup T] [Module K T] in
/-- A vector of the span vanishing at every pivot is zero. -/
theorem eq_zero_of_mem_spanE {E : List (Entry K m T)} (hE : IsEch E) {x : Fin m → K}
    (hx : x ∈ spanE E) (hz : ∀ e ∈ E, x e.1 = 0) : x = 0 := by
  induction hE generalizing x with
  | nil => simpa using hx
  | @snoc E p b u hE hp h0 ih =>
    rw [spanE_snoc] at hx
    obtain ⟨y, hy, z, hz', rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz'
    have hy0 : y = 0 := by
      refine ih hy fun e he => ?_
      have := hz e (List.mem_append_left _ he)
      simpa [h0 e he] using this
    have hc : c = 0 := by
      have := hz (p, b, u) (by simp)
      simpa [hy0, hp] using this
    simp [hy0, hc]

/-- The zero test: the reduction vanishes exactly when the vector lies in the span. -/
theorem reduce_eq_zero_iff {E : List (Entry K m T)} (hE : IsEch E) (v : (Fin m → K) × T) :
    (reduce E v).1 = 0 ↔ v.1 ∈ spanE E := by
  constructor
  · intro h
    simpa [h] using sub_reduce_mem E v
  · intro h
    refine eq_zero_of_mem_spanE hE ?_ (reduce_pivot hE v)
    have := Submodule.sub_mem _ h (sub_reduce_mem E v)
    simpa using this

/-- Tags consistent with a linear map: every vector is the image of its tag. -/
def Tagged (L : T →ₗ[K] (Fin m → K)) (E : List (Entry K m T)) : Prop :=
  ∀ e ∈ E, e.2.1 = L e.2.2

/-- With consistent tags, the change of the tag maps to the change of the vector. -/
theorem sub_reduce_eq_L {L : T →ₗ[K] (Fin m → K)} {E : List (Entry K m T)} (hE : Tagged L E)
    (v : (Fin m → K) × T) : v.1 - (reduce E v).1 = L (v.2 - (reduce E v).2) := by
  induction E using List.reverseRecOn with
  | nil => simp
  | append_singleton E e ih =>
    have ih := ih fun f hf => hE f (List.mem_append_left _ hf)
    have he := hE e (by simp)
    rw [reduce_snoc, step]
    dsimp only
    rw [map_sub, map_sub, map_smul, ← he]
    rw [map_sub] at ih
    have : v.1 - ((reduce E v).1 - (reduce E v).1 e.1 • e.2.1) =
        (v.1 - (reduce E v).1) + (reduce E v).1 e.1 • e.2.1 := by abel
    rw [this, ih]
    abel

/-- Coordinates: a vector of the span is the image of the negated tag of its reduction from
the zero tag. -/
theorem eq_L_neg_reduce {L : T →ₗ[K] (Fin m → K)} {E : List (Entry K m T)} (hE : IsEch E)
    (hT : Tagged L E) {x : Fin m → K} (hx : x ∈ spanE E) : x = L (-(reduce E (x, 0)).2) := by
  have h0 := (reduce_eq_zero_iff hE (x, 0)).2 hx
  have := sub_reduce_eq_L hT (x, 0)
  simpa [h0] using this

/-- The first coordinate where a vector is nonzero. -/
def pivot? [DecidableEq K] (w : Fin m → K) : Option (Fin m) :=
  (List.finRange m).find? fun i => w i ≠ 0

/-- A vector is nonzero at its pivot. -/
theorem pivot?_some [DecidableEq K] {w : Fin m → K} {i : Fin m} (h : pivot? w = some i) :
    w i ≠ 0 := by
  have := List.find?_some h
  simpa using this

/-- A vector without pivot is zero. -/
theorem pivot?_none [DecidableEq K] {w : Fin m → K} (h : pivot? w = none) : w = 0 := by
  funext i
  have := List.find?_eq_none.1 h i (List.mem_finRange i)
  simpa using this

/-- The entry made from a nonzero reduced vector at a pivot: scaled to value one there. -/
def mkEntry (p : Fin m) (w : (Fin m → K) × T) : Entry K m T :=
  (p, (w.1 p)⁻¹ • w.1, (w.1 p)⁻¹ • w.2)

/-- Appending the scaled reduction keeps an echelon list. -/
theorem isEch_snoc_mkEntry {E : List (Entry K m T)} (hE : IsEch E) (v : (Fin m → K) × T)
    {p : Fin m} (hp : (reduce E v).1 p ≠ 0) : IsEch (E ++ [mkEntry p (reduce E v)]) := by
  refine IsEch.snoc hE ?_ ?_
  · simp [hp]
  · intro e he
    simp [reduce_pivot hE v e he]

/-- Appending the scaled reduction adds the vector to the span. -/
theorem spanE_snoc_mkEntry (E : List (Entry K m T)) (v : (Fin m → K) × T) {p : Fin m}
    (hp : (reduce E v).1 p ≠ 0) :
    spanE (E ++ [mkEntry p (reduce E v)]) = spanE E ⊔ K ∙ v.1 := by
  rw [spanE_snoc]
  have hd := sub_reduce_mem E v
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.smul_mem _ _ ?_
    have : (reduce E v).1 = v.1 - (v.1 - (reduce E v).1) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left hd)
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    have : v.1 = (v.1 - (reduce E v).1) + (reduce E v).1 p • ((reduce E v).1 p)⁻¹ •
        (reduce E v).1 := by
      rw [smul_smul, mul_inv_cancel₀ hp, one_smul]; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hd)
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))

/-- Appending the scaled reduction keeps tags consistent when the input is consistent. -/
theorem tagged_snoc_mkEntry {L : T →ₗ[K] (Fin m → K)} {E : List (Entry K m T)}
    (hT : Tagged L E) {v : (Fin m → K) × T} (hv : v.1 = L v.2) (p : Fin m) :
    Tagged L (E ++ [mkEntry p (reduce E v)]) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact hT e he
  · rw [List.mem_singleton.1 he]
    have h := sub_reduce_eq_L hT v
    have : (reduce E v).1 = L (reduce E v).2 := by
      rw [map_sub, ← hv] at h
      have h' := congrArg (fun x => v.1 - x) h
      simpa using h'
    simp [mkEntry, this]

end Echelon

end SkewFields
