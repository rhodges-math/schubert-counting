module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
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
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Set.Monoid
public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Minimizing faces of the convex hull of a finite set

Let `S` be a finite set in a real vector space and `φ` a linear map to an ordered vector space `V`
in which positive multiples of positive elements are positive (for instance `ℝ`, or `ℝ^N` in
the lexicographic order of §2.6). On the convex hull of `S`, `φ` is bounded below by its least
value `m` on `S`, and the points of the hull where `φ = m` form the convex hull of the points of
`S` where `φ = m` (`minFace_eq`). A point of `S` that is the unique maximizer of a real linear
functional on `S` is an extreme point of the hull (`mem_extremePoints_of_unique_max`). These
are the facts about faces of polytopes used for the face of a consistent label and for the
uniqueness of the maximizer `W*`.
-/

@[expose] public section

namespace Counting

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
  [LinearOrder V] [IsOrderedAddMonoid V]

omit [IsOrderedAddMonoid V] in
/-- Nonnegative multiples of nonnegative elements are nonnegative. -/
theorem smul_nonneg_of_pos (hV : ∀ (c : ℝ) (v : V), 0 < c → 0 < v → 0 < c • v) {c : ℝ} {v : V}
    (hc : 0 ≤ c) (hv : 0 ≤ v) : 0 ≤ c • v := by
  rcases hc.lt_or_eq with hc | rfl
  · rcases hv.lt_or_eq with hv | rfl
    · exact (hV c v hc hv).le
    · rw [smul_zero]
  · rw [zero_smul]

omit [LinearOrder V] [IsOrderedAddMonoid V] in
/-- The level set of a linear map is convex. -/
theorem convex_level (φ : E →ₗ[ℝ] V) (m : V) : Convex ℝ {y : E | φ y = m} := by
  intro y hy y' hy' s t _ _ hst
  simp only [Set.mem_ofPred_eq] at hy hy' ⊢
  rw [map_add, map_smul, map_smul, hy, hy', ← add_smul, hst, one_smul]

/-- **Linear maps on the convex hull of a finite set.** If `m ≤ φ s` on `S`, then `m ≤ φ x` on the
convex hull, and `φ x = m` only on the convex hull of the points of `S` where `φ = m`. -/
theorem le_of_mem_convexHull (hV : ∀ (c : ℝ) (v : V), 0 < c → 0 < v → 0 < c • v)
    (φ : E →ₗ[ℝ] V) (S : Finset E) {m : V} (hm : ∀ s ∈ S, m ≤ φ s) {x : E}
    (hx : x ∈ convexHull ℝ (S : Set E)) :
    m ≤ φ x ∧ (φ x = m → x ∈ convexHull ℝ {s | s ∈ S ∧ φ s = m}) := by
  classical
  have hc : {s | s ∈ S ∧ φ s = m} = ((S.filter fun s => φ s = m : Finset E) : Set E) := by
    ext s
    simp
  rw [hc]
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull.1 hx
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hwx
  have hφ : φ x - m = ∑ y ∈ S, w y • (φ y - m) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, ← hwx,
      map_sum, map_smul, id]
  have hterm : ∀ y ∈ S, 0 ≤ w y • (φ y - m) := fun y hy =>
    smul_nonneg_of_pos hV (hw0 y hy) (sub_nonneg.2 (hm y hy))
  have hsum : 0 ≤ ∑ y ∈ S, w y • (φ y - m) := Finset.sum_nonneg hterm
  refine ⟨sub_nonneg.1 (hφ ▸ hsum), fun hxm => ?_⟩
  have h0 : ∑ y ∈ S, w y • (φ y - m) = 0 := by rw [← hφ, hxm, sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0
  have hlev : ∀ y ∈ S, w y ≠ 0 → φ y = m := by
    intro y hy hwy
    have hpos : 0 < w y := lt_of_le_of_ne (hw0 y hy) (Ne.symm hwy)
    by_contra hne
    have := hV (w y) (φ y - m) hpos (sub_pos.2 (lt_of_le_of_ne (hm y hy) (Ne.symm hne)))
    rw [hz y hy] at this
    exact lt_irrefl _ this
  refine Finset.mem_convexHull.2 ⟨w, fun y hy => hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne fun y hy hwy => hlev y hy hwy, hw1]
  · have h1 : ∑ y ∈ S.filter (fun s => φ s = m), w y = 1 := by
      rw [Finset.sum_filter_of_ne fun y hy hwy => hlev y hy hwy, hw1]
    rw [Finset.centerMass_eq_of_sum_1 _ _ h1, ← hwx]
    refine Finset.sum_filter_of_ne fun y hy hwy => hlev y hy ?_
    rintro h
    rw [h, zero_smul] at hwy
    exact hwy rfl

/-- **The minimizing face.** If `s₀ ∈ S` minimizes `φ` on `S`, the points of the convex hull
minimizing `φ` form the convex hull of the points of `S` with the least value. -/
theorem minFace_eq (hV : ∀ (c : ℝ) (v : V), 0 < c → 0 < v → 0 < c • v) (φ : E →ₗ[ℝ] V)
    (S : Finset E) {s₀ : E} (hs₀ : s₀ ∈ S) (hm : ∀ s ∈ S, φ s₀ ≤ φ s) :
    {x | x ∈ convexHull ℝ (S : Set E) ∧ ∀ y ∈ convexHull ℝ (S : Set E), φ x ≤ φ y} =
      convexHull ℝ {s | s ∈ S ∧ φ s = φ s₀} := by
  ext x
  constructor
  · rintro ⟨hx, hmin⟩
    have h1 := hmin s₀ (subset_convexHull ℝ _ hs₀)
    exact (le_of_mem_convexHull hV φ S hm hx).2
      (le_antisymm h1 (le_of_mem_convexHull hV φ S hm hx).1)
  · intro hx
    have hsub : {s | s ∈ S ∧ φ s = φ s₀} ⊆ (S : Set E) := fun y hy => hy.1
    have hlev : φ x = φ s₀ := convexHull_min (s := {s | s ∈ S ∧ φ s = φ s₀}) (fun y hy => hy.2)
      (convex_level φ (φ s₀)) hx
    refine ⟨convexHull_mono hsub hx, fun y hy => ?_⟩
    rw [hlev]
    exact (le_of_mem_convexHull hV φ S hm hy).1

/-- **Unique maximizers are extreme points.** A point `t ∈ T` with `ψ s < ψ t` for every other
`s ∈ T` is an extreme point of the convex hull of `T`. -/
theorem mem_extremePoints_of_unique_max (T : Finset E) {t : E} (ht : t ∈ T) (ψ : E →ₗ[ℝ] ℝ)
    (h : ∀ s ∈ T, s ≠ t → ψ s < ψ t) : t ∈ (convexHull ℝ (T : Set E)).extremePoints ℝ := by
  classical
  have hV : ∀ (c v : ℝ), 0 < c → 0 < v → 0 < c • v := fun c v hc hv => by
    rw [smul_eq_mul]; exact mul_pos hc hv
  have hm : ∀ s ∈ T, -ψ t ≤ (-ψ) s := fun s hs => by
    by_cases e : s = t
    · rw [e]; rfl
    · simp only [LinearMap.neg_apply, neg_le_neg_iff]; exact (h s hs e).le
  have hfil : {s | s ∈ T ∧ (-ψ) s = -ψ t} = {t} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, LinearMap.neg_apply, neg_inj]
    constructor
    · rintro ⟨hs, he⟩
      by_contra hne
      exact (h s hs hne).ne he
    · rintro rfl
      exact ⟨ht, rfl⟩
  have key : ∀ x ∈ convexHull ℝ (T : Set E), ψ x = ψ t → x = t := fun x hx hxt => by
    have := (le_of_mem_convexHull hV (-ψ) T hm hx).2 (by simp [hxt])
    rw [hfil, convexHull_singleton] at this
    exact this
  refine mem_extremePoints.2 ⟨subset_convexHull ℝ _ ht, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hc, hct⟩ := hseg
  have h1 := (le_of_mem_convexHull hV (-ψ) T hm hx₁).1
  have h2 := (le_of_mem_convexHull hV (-ψ) T hm hx₂).1
  simp only [LinearMap.neg_apply, neg_le_neg_iff] at h1 h2
  have h3 : ψ t = c₁ * ψ x₁ + c₂ * ψ x₂ := by
    rw [← hct, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have k1 : 0 ≤ c₁ * (ψ t - ψ x₁) := mul_nonneg hc₁.le (sub_nonneg.2 h1)
  have k2 : 0 ≤ c₂ * (ψ t - ψ x₂) := mul_nonneg hc₂.le (sub_nonneg.2 h2)
  have hs : c₁ * (ψ t - ψ x₁) + c₂ * (ψ t - ψ x₂) = 0 := by
    have : c₁ * (ψ t - ψ x₁) + c₂ * (ψ t - ψ x₂) =
        (c₁ + c₂) * ψ t - (c₁ * ψ x₁ + c₂ * ψ x₂) := by ring
    rw [this, hc, ← h3]
    ring
  have z1 : c₁ * (ψ t - ψ x₁) = 0 := by linarith
  have z2 : c₂ * (ψ t - ψ x₂) = 0 := by linarith
  have e1 : ψ x₁ = ψ t :=
    (sub_eq_zero.1 ((mul_eq_zero.1 z1).resolve_left hc₁.ne')).symm
  have e2 : ψ x₂ = ψ t :=
    (sub_eq_zero.1 ((mul_eq_zero.1 z2).resolve_left hc₂.ne')).symm
  exact ⟨key x₁ hx₁ e1, key x₂ hx₂ e2⟩

end Counting
