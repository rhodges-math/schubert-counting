module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Reading a word on a path (the last step of the product bounds)

For matrices `U_f` over a commutative ring `K` (one for each incidence `f`) and a word
`w = f_1 ⋯ f_k`, take `h = k + 1` and put `z_i E_{i+1,i}` in `Z_{f_i}`, adding the summands on
repeated letters, with independent scalar markers `z_i` (`MvPolynomial (Fin k) K`). Then
`N = ∑_f U_f ⊗ Z_f` is `pathPert U w`, and:
* `pow_pathPert`: the entries of `N^m` follow the edges of the path, with the products
  `U_{f_j} ⋯ U_{f_i}` of the letters (`segProd`);
* `pathPert_pow_length`: `N^{k+1} = 0`.

Indices are zero-based: vertex `i + 1` of the path is `i : Fin (k + 1)`.
-/

@[expose] public section

namespace Counting

open Matrix Finset MvPolynomial

variable {K : Type*} [CommRing K] {ι F : Type*} [Fintype ι] [DecidableEq ι]
  (U : F → Matrix ι ι K) (w : List F)

/-- `U_{w_i}`, and `1` past the end of the word. -/
def uAt (i : ℕ) : Matrix ι ι K := if h : i < w.length then U (w.get ⟨i, h⟩) else 1

/-- The marker `z_i`, and `1` past the end of the word. -/
noncomputable def zAt (i : ℕ) : MvPolynomial (Fin w.length) K :=
  if h : i < w.length then X ⟨i, h⟩ else 1

/-- `U_{w_{β+m-1}} ⋯ U_{w_β}`: the product along the path from vertex `β` to vertex `β + m`. -/
def segProd (β : ℕ) : ℕ → Matrix ι ι K
  | 0 => 1
  | m + 1 => uAt U w (β + m) * segProd β m

/-- `z_{β+m-1} ⋯ z_β`. -/
noncomputable def segMon (β : ℕ) : ℕ → MvPolynomial (Fin w.length) K
  | 0 => 1
  | m + 1 => zAt w (β + m) * segMon β m

/-- **The path perturbation** `N = ∑_f U_f ⊗ Z_f`: the block `(β + 1, β)` is `U_{w_β} z_β`. -/
noncomputable def pathPert :
    Matrix (ι × Fin (w.length + 1)) (ι × Fin (w.length + 1)) (MvPolynomial (Fin w.length) K) :=
  fun p p' => if p.2.val = p'.2.val + 1 then C (uAt U w p'.2.val p.1 p'.1) * zAt w p'.2.val
    else 0

/-- **The entries of `N^m` follow the path**: the block `(α, β)` of `N^m` is
`U_{w_{β+m-1}} ⋯ U_{w_β} z_{β+m-1} ⋯ z_β` if `α = β + m`, and zero otherwise. -/
theorem pow_pathPert (m : ℕ) (p p' : ι × Fin (w.length + 1)) :
    (pathPert U w ^ m) p p' = if p.2.val = p'.2.val + m then
      C (segProd U w p'.2.val m p.1 p'.1) * segMon w p'.2.val m else 0 := by
  induction m generalizing p with
  | zero =>
    rw [pow_zero]
    rcases p with ⟨r, α⟩
    rcases p' with ⟨c, β⟩
    by_cases h : α = β
    · subst h; simp [Matrix.one_apply, segProd, segMon]
    · have h' : α.val ≠ β.val + 0 := fun e => h (Fin.ext (by simpa using e))
      rw [ite_eq_right h', Matrix.one_apply, ite_eq_right]
      intro e; exact h (congrArg Prod.snd e)
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hα : p.2.val = p'.2.val + (m + 1)
    · have hlt : p'.2.val + m < w.length + 1 := by have := p.2.isLt; omega
      rw [ite_eq_left hα]
      have hγ : ∀ r', ∑ γ : Fin (w.length + 1), pathPert U w p (r', γ) *
          (pathPert U w ^ m) (r', γ) p' =
          C (uAt U w (p'.2.val + m) p.1 r') * zAt w (p'.2.val + m) *
            (C (segProd U w p'.2.val m r' p'.1) * segMon w p'.2.val m) := by
        intro r'
        rw [Finset.sum_eq_single ⟨p'.2.val + m, hlt⟩]
        · rw [ih (r', _)]
          have e1 : (p.2 : ℕ) = p'.2.val + m + 1 := by omega
          simp [pathPert, e1]
        · intro γ _ hγ
          rw [ih (r', γ), ite_eq_right, mul_zero]
          intro e; exact hγ (Fin.ext e)
        · simp
      simp only [hγ]
      simp only [segProd, segMon, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r' _ => ?_
      ring
    · rw [ite_eq_right hα]
      refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun γ _ => ?_
      rw [ih (r', γ)]
      simp only [pathPert]
      split_ifs with h1 h2
      · exact absurd (by omega) hα
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]

/-- `N^{k+1} = 0`. -/
theorem pathPert_pow_length : pathPert U w ^ (w.length + 1) = 0 := by
  ext p p'
  rw [pow_pathPert, ite_eq_right, Matrix.zero_apply]
  intro h; have := p.2.isLt; omega

/-- `(-A)^m = (-1)^m • A^m`. -/
theorem neg_pow_smul {P : Type*} [CommRing P] (A : Matrix (ι × Fin (w.length + 1))
    (ι × Fin (w.length + 1)) P) (m : ℕ) : (-A) ^ m = ((-1 : P) ^ m) • A ^ m := by
  rw [← neg_one_smul P A, smul_pow]

end Counting
