import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Pi

/-! # Hankel matrices, Hankel rank and linear representations

Let `f` be a function on words `List L` (strings in an alphabet `L`) with values in a field `K`.
The Hankel matrix has entries `f(p s)` (ordinary concatenation). Its row at `p`, the
function `s ↦ f(p s)`, is the derivative at `p` (`SkewFields.wordDeriv`); the Hankel rank
`SkewFields.hankelRank f` is the dimension of the span of the derivatives.

* `SkewFields.hankelRank_le_of_cols`: if all columns `p ↦ f(p s)` lie in the span of `n`
  functions, then the Hankel rank is at most `n` (row rank is bounded by column rank).
* A linear representation (`SkewFields.LinRep`) of dimension `r` is a row `α`, matrices `M_ℓ` and
  a column `β` with `f(w) = α M_w β`; it bounds the Hankel rank by `r`
  (`SkewFields.LinRep.hankelRank_eval_le`).
-/

namespace SkewFields

open Set Cardinal Matrix

variable {L K : Type*}

/-- The derivative of `f` at the prefix `p`: the function `s ↦ f(p s)`, the row of the Hankel
matrix at `p`. -/
def wordDeriv (f : List L → K) (p : List L) : List L → K := fun s => f (p ++ s)

/-- The Hankel matrix `(f(p s))_{p, s}`. -/
def hankel (f : List L → K) : Matrix (List L) (List L) K := Matrix.of fun p s => f (p ++ s)

/-- The derivative of `f` at `p` is `s ↦ f(p s)`. -/
theorem wordDeriv_apply (f : List L → K) (p s : List L) : wordDeriv f p s = f (p ++ s) := rfl

/-- The derivative at the empty word is the function itself. -/
@[simp] theorem wordDeriv_nil (f : List L → K) : wordDeriv f [] = f := rfl

variable [Field K]

/-- The span of the derivatives: the row space of the Hankel matrix. -/
def derivSpan (f : List L → K) : Submodule K (List L → K) :=
  Submodule.span K (range (wordDeriv f))

/-- The Hankel rank: the dimension of the span of the derivatives of `f`. -/
noncomputable def hankelRank (f : List L → K) : Cardinal := Module.rank K (derivSpan f)

/-- Every derivative lies in the span of the derivatives. -/
theorem wordDeriv_mem_derivSpan (f : List L → K) (p : List L) : wordDeriv f p ∈ derivSpan f :=
  Submodule.subset_span ⟨p, rfl⟩

/-- If every derivative lies in the span of a finite family `b`, the Hankel rank is at most the
size of the family. -/
theorem hankelRank_le_of_derivs {α : Type*} [Fintype α] (f : List L → K)
    (b : α → List L → K) (h : ∀ p, wordDeriv f p ∈ Submodule.span K (range b)) :
    hankelRank f ≤ Fintype.card α := by
  have h1 : derivSpan f ≤ Submodule.span K (range b) :=
    Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact h p)
  have h2 : #(range b) ≤ Fintype.card α := by
    have := Cardinal.mk_range_le_lift (f := b)
    simpa using this
  calc hankelRank f ≤ Module.rank K (Submodule.span K (range b)) := Submodule.rank_mono h1
    _ ≤ #(range b) := rank_span_le _
    _ ≤ Fintype.card α := h2

/-- Row rank is bounded by column rank: if every column `p ↦ f(p s)` of the Hankel matrix lies in
the span of `n` functions, then the Hankel rank is at most `n`. -/
theorem hankelRank_le_of_cols {α : Type*} [Fintype α] (f : List L → K) (b : α → List L → K)
    (h : ∀ s, (fun p => f (p ++ s)) ∈ Submodule.span K (range b)) :
    hankelRank f ≤ Fintype.card α := by
  choose c hc using fun s => (Submodule.mem_span_range_iff_exists_fun K).mp (h s)
  refine hankelRank_le_of_derivs f (fun i s => c s i) fun p => ?_
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i => b i p, ?_⟩
  funext s
  have := congrFun (hc s) p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [wordDeriv_apply, ← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A linear representation of dimension `σ`: a start row, a transition matrix for each letter and
a terminal column, representing `w ↦ α M_w β`. -/
structure LinRep (K L σ : Type*) where
  /-- The start row `α`. -/
  start : σ → K
  /-- The transition matrix `M_ℓ` of a letter. -/
  trans : L → Matrix σ σ K
  /-- The terminal column `β`. -/
  term : σ → K

namespace LinRep

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (R : LinRep K L σ)

/-- The product `M_w = M_{w_1} ⋯ M_{w_j}` along a word. -/
def mat (w : List L) : Matrix σ σ K := (w.map R.trans).prod

/-- The represented function `w ↦ α M_w β`. -/
def eval (w : List L) : K := R.start ⬝ᵥ (R.mat w *ᵥ R.term)

/-- The matrix of the empty word is the identity. -/
@[simp] theorem mat_nil : R.mat [] = 1 := rfl

/-- The matrix of `ℓ w` is `M_ℓ M_w`. -/
theorem mat_cons (ℓ : L) (w : List L) : R.mat (ℓ :: w) = R.trans ℓ * R.mat w := by
  simp [mat]

/-- The matrix of a concatenation is the product of the matrices. -/
theorem mat_append (p s : List L) : R.mat (p ++ s) = R.mat p * R.mat s := by
  simp [mat]

/-- The value at a concatenation `p s` is `(α M_p) · (M_s β)`. -/
theorem eval_append (p s : List L) :
    R.eval (p ++ s) = (R.start ᵥ* R.mat p) ⬝ᵥ (R.mat s *ᵥ R.term) := by
  rw [eval, mat_append, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

/-- A representation bounds the Hankel rank by its dimension. -/
theorem hankelRank_eval_le : hankelRank R.eval ≤ Fintype.card σ := by
  refine hankelRank_le_of_derivs R.eval (fun i s => (R.mat s *ᵥ R.term) i) fun p => ?_
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i => (R.start ᵥ* R.mat p) i, ?_⟩
  funext s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wordDeriv_apply, eval_append,
    dotProduct]

end LinRep

end SkewFields
