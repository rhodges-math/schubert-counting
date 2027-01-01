module

public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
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
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-! # The regular representation on polynomial matrices

The setting of Lemma 7.8: a division ring `E`, finite-dimensional over a field `k` of central
scalars (the center itself in the text), `r = dim_k E`, and the left regular representation
`ρ : E → Mat_r(k)` in a fixed basis (`rectDivRho`). Since `ρ` is a `k`-algebra homomorphism
and `x` is central, replacing each entry `∑ b_n xⁿ` of a polynomial matrix by the `r × r`
block `∑ ρ(b_n) xⁿ` is the algebra homomorphism (7.10)
`Mat_t(E[x]) → Mat_{rt}(k[x])`, `M(x) ↦ M̂(x)` (`rectDivHatHom`); it is multiplicative also
for rectangular matrices (`rectDivHat_mul`), and evaluation at `α ∈ k` commutes with it.

The polynomial `g(c x)` for a central `c` is `rectDivScale c g`.
-/

@[expose] public section

namespace Counting

open Polynomial Matrix Module

variable (k E : Type*) [Field k] [DivisionRing E] [Algebra k E] [FiniteDimensional k E]

/-- The left regular representation `ρ : E → Mat_r(k)`, `r = dim_k E`, in a fixed basis. -/
noncomputable def rectDivRho : E →ₐ[k] Matrix (Fin (finrank k E)) (Fin (finrank k E)) k :=
  Algebra.leftMulMatrix (Module.finBasis k E)

/-- The entrywise image `∑ ρ(b_n) xⁿ` of a polynomial `∑ b_n xⁿ ∈ E[x]`, an `r × r` matrix
over `k[x]`. -/
noncomputable def rectDivHatPoly :
    E[X] →ₐ[k] Matrix (Fin (finrank k E)) (Fin (finrank k E)) k[X] :=
  matPolyEquiv.symm.toAlgHom.comp (Polynomial.mapAlgHom (rectDivRho k E))

variable {E}

/-- The block `M̂(x)` of a polynomial matrix: the entry `M_{ij}` becomes the block
`∑ ρ(b_n) xⁿ` at the rows `(i, ·)` and columns `(j, ·)`. -/
noncomputable def rectDivHat {I J : Type*} (M : Matrix I J E[X]) :
    Matrix (I × Fin (finrank k E)) (J × Fin (finrank k E)) k[X] :=
  Matrix.comp I J (Fin (finrank k E)) (Fin (finrank k E)) k[X] (M.map (rectDivHatPoly k E))

/-- **(7.10).** The algebra homomorphism `Mat_t(E[x]) → Mat_{rt}(k[x])`, `M(x) ↦ M̂(x)`. -/
noncomputable def rectDivHatHom (t : ℕ) :
    Matrix (Fin t) (Fin t) E[X] →ₐ[k]
      Matrix (Fin t × Fin (finrank k E)) (Fin t × Fin (finrank k E)) k[X] :=
  (Matrix.compAlgEquiv (Fin t) (Fin (finrank k E)) k[X] k).toAlgHom.comp
    (rectDivHatPoly k E).mapMatrix

variable {k}

/-- The entries of `M̂`. -/
theorem rectDivHat_apply {I J : Type*} (M : Matrix I J E[X]) (i : I) (j : J)
    (a b : Fin (finrank k E)) :
    rectDivHat k M (i, a) (j, b) = rectDivHatPoly k E (M i j) a b := rfl

/-- The coefficients of `∑ ρ(b_n) xⁿ` are the `ρ(b_n)`. -/
theorem rectDivHatPoly_coeff (p : E[X]) (a b : Fin (finrank k E)) (n : ℕ) :
    (rectDivHatPoly k E p a b).coeff n = rectDivRho k E (p.coeff n) a b := by
  simp [rectDivHatPoly]

/-- `M ↦ M̂` is multiplicative on rectangular matrices. -/
theorem rectDivHat_mul {I J L : Type*} [Fintype J] (M : Matrix I J E[X]) (N : Matrix J L E[X]) :
    rectDivHat k (M * N) = rectDivHat k M * rectDivHat k N := by
  ext ⟨i, a⟩ ⟨l, c⟩
  simp only [rectDivHat_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

/-- `1̂ = 1`. -/
theorem rectDivHat_one {I : Type*} [DecidableEq I] :
    rectDivHat k (1 : Matrix I I E[X]) = (1 : Matrix (I × Fin (finrank k E)) _ k[X]) := by
  rw [rectDivHat, Matrix.map_one _ (map_zero _) (map_one _)]
  exact Matrix.comp_one

/-- Evaluation at `α ∈ k` commutes with `p ↦ ∑ ρ(b_n) xⁿ`. -/
theorem rectDivHatPoly_eval (p : E[X]) (α : k) (a b : Fin (finrank k E)) :
    (rectDivHatPoly k E p a b).eval α = rectDivRho k E (p.eval (algebraMap k E α)) a b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, eval_add, hp, hq, eval_add, map_add, Matrix.add_apply]
  | monomial n c =>
    have hm : rectDivHatPoly k E (monomial n c) a b = monomial n (rectDivRho k E c a b) := by
      ext q
      rw [rectDivHatPoly_coeff, coeff_monomial_apply, coeff_monomial_apply]
      split_ifs <;> simp
    rw [hm, eval_monomial, eval_monomial, ← map_pow, map_mul, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      smul_eq_mul, mul_comm]

/-- The polynomial `g(c x) = ∑ g_n cⁿ xⁿ`. -/
noncomputable def rectDivScale (c : E) (g : E[X]) : E[X] :=
  g.sum fun n b => monomial n (b * c ^ n)

/-- The coefficients of `g(c x)`. -/
theorem rectDivScale_coeff (c : E) (g : E[X]) (n : ℕ) :
    (rectDivScale c g).coeff n = g.coeff n * c ^ n := by
  rw [rectDivScale, Polynomial.sum, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_mul]

/-- `g(c x)` has degree at most that of `g`. -/
theorem rectDivScale_natDegree (c : E) (g : E[X]) :
    (rectDivScale c g).natDegree ≤ g.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [rectDivScale_coeff, coeff_eq_zero_of_natDegree_lt hn, zero_mul]

omit [FiniteDimensional k E] in
/-- For central `y, z ∈ k`, `g(y x)` evaluated at `z` is `g(y z)`. -/
theorem rectDivScale_eval (y z : k) (g : E[X]) :
    (rectDivScale (algebraMap k E y) g).eval (algebraMap k E z) =
      g.eval (algebraMap k E (y * z)) := by
  have hn : g.natDegree < g.natDegree + 1 := Nat.lt_succ_self _
  rw [eval_eq_sum_range' ((rectDivScale_natDegree _ g).trans_lt hn), eval_eq_sum_range' hn]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [rectDivScale_coeff, mul_assoc, ← map_pow, ← map_pow, ← map_mul, ← mul_pow, map_pow]

end Counting
