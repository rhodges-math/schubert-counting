module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic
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
public import Lean.Meta.Tactic.Simp.Rewrite
public import Lean.Meta.Tactic.Split
public import Lean.Meta.Transform
public import Lean.Meta.WHNF
public import Lean.Parser.Module.Syntax
public import Lean.Parser.Syntax
public import Lean.Parser.Term.Basic
public import Lean.PrettyPrinter.Delaborator.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.TypeStar

/-!
# Ellipsoids of positive semidefinite forms

For a real square matrix `A` and a point `a`, the ellipsoid `E(A, a)` is the set of points `x`
with `(u · (x − a))² ≤ uᵀ A u` for every direction `u` (`Ellipsoid.ellipsoid`). For a positive
definite symmetric `A` this is the usual ellipsoid `{x | (x − a)ᵀ A⁻¹ (x − a) ≤ 1}`, and every
point `x` of it has `x − a = A w` with `wᵀ A w ≤ 1` (`Ellipsoid.exists_mulVec_of_mem`). The
description by support functions needs no inverse, and it is monotone in the form: if
`uᵀ A u ≤ uᵀ B u` for all `u`, then `E(A, a) ⊆ E(B, a)`.

The basic tool is the Cauchy–Schwarz inequality `(uᵀ A v)² ≤ (uᵀ A u)(vᵀ A v)` for a symmetric
positive semidefinite form (`Ellipsoid.bil_sq_le`).

## Main definitions

* `Ellipsoid.bil A u v`: the bilinear form `uᵀ A v`.
* `Ellipsoid.form A u`: the quadratic form `uᵀ A u`.
* `Ellipsoid.FormLe A B`: `uᵀ A u ≤ uᵀ B u` for all `u`.
* `Ellipsoid.ellipsoid A a`: the ellipsoid of `A` centred at `a`.

## Main results

* `Ellipsoid.bil_sq_le`: Cauchy–Schwarz for symmetric positive semidefinite forms.
* `Ellipsoid.exists_mulVec_of_mem`: the primal description of the points of an ellipsoid.
* `Ellipsoid.mem_ellipsoid_of_shift`: a blown-up ellipsoid with a displaced centre contains the
  original one.
* `Ellipsoid.mem_ellipsoid_smul_one`: a ball lies in the ellipsoid of a multiple of the identity.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {n : Type*} [Fintype n]

/-- The bilinear form `uᵀ A v` of a square real matrix `A`. -/
def bil (A : Matrix n n ℝ) (u v : n → ℝ) : ℝ := u ⬝ᵥ A *ᵥ v

/-- The quadratic form `uᵀ A u` of a square real matrix `A`. -/
def form (A : Matrix n n ℝ) (u : n → ℝ) : ℝ := bil A u u

/-- The order of quadratic forms: `uᵀ A u ≤ uᵀ B u` for every `u`. -/
def FormLe (A B : Matrix n n ℝ) : Prop := ∀ u, form A u ≤ form B u

/-- The ellipsoid of the form `A` centred at `a`: the points `x` with `(u · (x − a))² ≤ uᵀ A u`
for every `u`. -/
def ellipsoid (A : Matrix n n ℝ) (a : n → ℝ) : Set (n → ℝ) :=
  {x | ∀ u, (u ⬝ᵥ (x - a)) ^ 2 ≤ form A u}

/-! ### Bilinear algebra -/

/-- The bilinear form is additive in its left argument. -/
theorem bil_add_left (A : Matrix n n ℝ) (u u' v : n → ℝ) :
    bil A (u + u') v = bil A u v + bil A u' v := by
  simp [bil, add_dotProduct]

/-- The bilinear form is additive in its right argument. -/
theorem bil_add_right (A : Matrix n n ℝ) (u v v' : n → ℝ) :
    bil A u (v + v') = bil A u v + bil A u v' := by
  simp [bil, mulVec_add, dotProduct_add]

/-- The bilinear form is homogeneous in its left argument. -/
theorem bil_smul_left (A : Matrix n n ℝ) (c : ℝ) (u v : n → ℝ) :
    bil A (c • u) v = c * bil A u v := by
  simp [bil, smul_dotProduct]

/-- The bilinear form is homogeneous in its right argument. -/
theorem bil_smul_right (A : Matrix n n ℝ) (c : ℝ) (u v : n → ℝ) :
    bil A u (c • v) = c * bil A u v := by
  simp [bil, mulVec_smul, dotProduct_smul]

/-- The bilinear form respects differences in its left argument. -/
theorem bil_sub_left (A : Matrix n n ℝ) (u u' v : n → ℝ) :
    bil A (u - u') v = bil A u v - bil A u' v := by
  simp [bil, sub_dotProduct]

/-- The bilinear form respects differences in its right argument. -/
theorem bil_sub_right (A : Matrix n n ℝ) (u v v' : n → ℝ) :
    bil A u (v - v') = bil A u v - bil A u v' := by
  simp [bil, mulVec_sub, dotProduct_sub]

/-- A symmetric form is symmetric in its two arguments. -/
theorem bil_comm {A : Matrix n n ℝ} (hA : Aᵀ = A) (u v : n → ℝ) : bil A u v = bil A v u := by
  unfold bil
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

/-- The bilinear form of a sum of matrices. -/
theorem bil_add_mat (A B : Matrix n n ℝ) (u v : n → ℝ) :
    bil (A + B) u v = bil A u v + bil B u v := by
  simp [bil, add_mulVec, dotProduct_add]

/-- The bilinear form of a difference of matrices. -/
theorem bil_sub_mat (A B : Matrix n n ℝ) (u v : n → ℝ) :
    bil (A - B) u v = bil A u v - bil B u v := by
  simp [bil, sub_mulVec, dotProduct_sub]

/-- The bilinear form of a multiple of a matrix. -/
theorem bil_smul_mat (c : ℝ) (A : Matrix n n ℝ) (u v : n → ℝ) :
    bil (c • A) u v = c * bil A u v := by
  simp [bil, smul_mulVec, dotProduct_smul]

/-- The form of a rank-one matrix `x yᵀ` is `(u · x)(y · v)`. -/
theorem bil_vecMulVec (x y u v : n → ℝ) :
    bil (vecMulVec x y) u v = (u ⬝ᵥ x) * (y ⬝ᵥ v) := by
  simp [bil, vecMulVec_mulVec, dotProduct_smul]; ring

/-- `u · (A v)` is the bilinear form. -/
theorem dotProduct_mulVec_eq_bil (A : Matrix n n ℝ) (u v : n → ℝ) : u ⬝ᵥ A *ᵥ v = bil A u v :=
  rfl

/-- The bilinear form of the identity is the dot product. -/
theorem bil_one (u v : n → ℝ) [DecidableEq n] : bil (1 : Matrix n n ℝ) u v = u ⬝ᵥ v := by
  simp [bil]

/-! ### Cauchy–Schwarz -/

/-- **Cauchy–Schwarz** for a symmetric positive semidefinite form. -/
theorem bil_sq_le {A : Matrix n n ℝ} (hA : Aᵀ = A) (hpos : ∀ u, 0 ≤ form A u) (u v : n → ℝ) :
    bil A u v ^ 2 ≤ form A u * form A v := by
  have h : ∀ t : ℝ, 0 ≤ form A v * (t * t) + 2 * bil A u v * t + form A u := by
    intro t
    have := hpos (u + t • v)
    simp only [form, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
      bil_comm hA v u] at this ⊢
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

/-! ### The primal description -/

/-- A point of the ellipsoid of an invertible form is `a + A w` with `wᵀ A w ≤ 1`. -/
theorem exists_mulVec_of_mem [DecidableEq n] {A : Matrix n n ℝ} (hdet : IsUnit A.det)
    {a x : n → ℝ} (hx : x ∈ ellipsoid A a) : ∃ w, x - a = A *ᵥ w ∧ form A w ≤ 1 := by
  refine ⟨A⁻¹ *ᵥ (x - a), ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · have h := hx (A⁻¹ *ᵥ (x - a))
    have he : form A (A⁻¹ *ᵥ (x - a)) = A⁻¹ *ᵥ (x - a) ⬝ᵥ (x - a) := by
      rw [form, bil, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [he] at h ⊢
    nlinarith

/-- Every point of an ellipsoid bounds the form: `(u · (x − a))² ≤ uᵀ A u` gives `0 ≤ uᵀ A u`. -/
theorem form_nonneg_of_mem {A : Matrix n n ℝ} {a x : n → ℝ} (hx : x ∈ ellipsoid A a)
    (u : n → ℝ) : 0 ≤ form A u :=
  (sq_nonneg _).trans (hx u)

/-! ### Comparison of ellipsoids -/

/-- **Blowing up absorbs a displaced centre.** If `μ uᵀ A u ≤ uᵀ B u`, the displacement `d`
satisfies `(u · d)² ≤ δ² uᵀ A u`, and `(1 + δ)² ≤ μ`, then `E(A, a) ⊆ E(B, a + d)`. -/
theorem mem_ellipsoid_of_shift {A B : Matrix n n ℝ} {μ δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : (1 + δ) ^ 2 ≤ μ) (hB : ∀ u, μ * form A u ≤ form B u) {a d x : n → ℝ}
    (hd : ∀ u, (u ⬝ᵥ d) ^ 2 ≤ δ ^ 2 * form A u) (hx : x ∈ ellipsoid A a) :
    x ∈ ellipsoid B (a + d) := by
  intro u
  have hF := form_nonneg_of_mem hx u
  have hp := hx u
  have hq := hd u
  have hxd : u ⬝ᵥ (x - (a + d)) = u ⬝ᵥ (x - a) - u ⬝ᵥ d := by
    rw [← dotProduct_sub]; congr 1; abel
  rw [hxd]
  set p := u ⬝ᵥ (x - a)
  set q := u ⬝ᵥ d
  set F := form A u
  have hpq : |p| * |q| ≤ δ * F := by
    rw [← abs_mul]
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc (p * q) ^ 2 = p ^ 2 * q ^ 2 := by ring
      _ ≤ F * (δ ^ 2 * F) := mul_le_mul hp hq (sq_nonneg _) hF
      _ = (δ * F) ^ 2 := by ring
  have hpq' : -(p * q) ≤ δ * F := by
    have := neg_abs_le (p * q); rw [abs_mul] at this; linarith
  calc (p - q) ^ 2 = p ^ 2 - 2 * (p * q) + q ^ 2 := by ring
    _ ≤ F + 2 * (δ * F) + δ ^ 2 * F := by linarith
    _ = (1 + δ) ^ 2 * F := by ring
    _ ≤ μ * F := mul_le_mul_of_nonneg_right hμ hF
    _ ≤ form B u := hB u

/-- A ball of squared radius `r` about `a` lies in the ellipsoid of `r • 1`. -/
theorem mem_ellipsoid_smul_one [DecidableEq n] {r : ℝ} {a x : n → ℝ}
    (hx : (x - a) ⬝ᵥ (x - a) ≤ r) : x ∈ ellipsoid (r • (1 : Matrix n n ℝ)) a := by
  intro u
  have hsymm : (1 : Matrix n n ℝ)ᵀ = 1 := transpose_one
  have hself : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ v := fun v =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hpos : ∀ v, 0 ≤ form (1 : Matrix n n ℝ) v := fun v => by
    simp only [form, bil_one]; exact hself v
  have h := bil_sq_le hsymm hpos u (x - a)
  simp only [form, bil_one, bil_smul_mat] at h ⊢
  have hu : 0 ≤ u ⬝ᵥ u := hself u
  nlinarith [mul_le_mul_of_nonneg_left hx hu]

end Ellipsoid
