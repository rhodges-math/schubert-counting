module

public import SchubertCounting.Paper.CountingRankEvalDomainNodes
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Expressions, flattening and rank (for the common domain)

* `exists_eval_skewD`: every element of `𝔻` is the value of a rational expression;
* `sumExpr`, `eval_sumExpr`: sums of expressions;
* `flatMat_mul`, `flatMat_one`, `isUnit_of_isUnit_flatMat`: flattening a matrix of `ℓ × ℓ`
  matrices is multiplicative;
* `rank_mul_eq_of_inverses`: if `P X = I` and `Y Q = I` then `X Y` has rank the inner size;
* `evalPencil_reindex`, `evalPencilR_reindex`, `isUnit_of_isUnit_reindex`: reindexing.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Exprs

variable {k : Type*} [Field k] {r : ℕ}

/-- Expressions over the series field descend to `𝔻`. -/
theorem exists_eval_skewD_aux {e : RatExpr k (Fin r)} {y : SeriesField k (Fin r) 0}
    (h : e.Eval (algebraMap k _) (SeriesField.U 0) y) :
    ∃ y' : SkewD k r,
      e.Eval (constD k r) (letterD k r) y' ∧ (y' : SeriesField k (Fin r) 0) = y := by
  induction h with
  | const c => exact ⟨_, .const c, rfl⟩
  | letter i => exact ⟨_, .letter i, rfl⟩
  | add _ _ ihf ihg =>
    obtain ⟨a, ha, rfl⟩ := ihf
    obtain ⟨b, hb, rfl⟩ := ihg
    exact ⟨a + b, .add ha hb, rfl⟩
  | mul _ _ ihf ihg =>
    obtain ⟨a, ha, rfl⟩ := ihf
    obtain ⟨b, hb, rfl⟩ := ihg
    exact ⟨a * b, .mul ha hb, rfl⟩
  | @inv f x y _ hxy _ ih =>
    obtain ⟨a, ha, rfl⟩ := ih
    have hne : a ≠ 0 := fun h0 => by
      rw [h0, Subfield.coe_zero, zero_mul] at hxy
      exact zero_ne_one hxy
    refine ⟨a⁻¹, .inv ha (mul_inv_cancel₀ hne) (inv_mul_cancel₀ hne), ?_⟩
    rw [Subfield.coe_inv]
    exact inv_eq_of_mul_eq_one_right hxy

/-- Every element of `𝔻` is the value of a rational expression. -/
theorem exists_eval_skewD (x : SkewD k r) :
    ∃ e : RatExpr k (Fin r), e.Eval (constD k r) (letterD k r) x := by
  obtain ⟨e, he⟩ := (mem_rationalClosure_iff (k := k) (ι := Fin r) 0 x.1).mp x.2
  obtain ⟨y, hy, hxy⟩ := exists_eval_skewD_aux he
  exact ⟨e, Subtype.ext hxy ▸ hy⟩

variable {ι : Type*}

/-- The sum of a list of expressions. -/
def sumExpr : List (RatExpr k ι) → RatExpr k ι
  | [] => .const 0
  | e :: es => .add e (sumExpr es)

/-- A sum of expressions evaluates to the sum of the values. -/
theorem eval_sumExpr {R : Type*} [Ring R] (c : k →+* R) (X : ι → R) {n : ℕ}
    (f : Fin n → RatExpr k ι) (x : Fin n → R) (h : ∀ i, (f i).Eval c X (x i)) :
    (sumExpr (List.ofFn f)).Eval c X (∑ i, x i) := by
  induction n with
  | zero =>
    have := RatExpr.Eval.const (c := c) (X := X) (0 : k)
    simpa [sumExpr] using this
  | succ n ih =>
    rw [List.ofFn_succ, sumExpr, Fin.sum_univ_succ]
    exact .add (h 0) (ih _ _ fun i => h i.succ)

end Exprs

section Flat

variable {K : Type*} [Field K] {ℓ : ℕ}

/-- Flattening is multiplicative. -/
theorem flatMat_mul {p q d : Type*} [Fintype d] (X : Matrix p d (Matrix (Fin ℓ) (Fin ℓ) K))
    (Y : Matrix d q (Matrix (Fin ℓ) (Fin ℓ) K)) : flatMat (X * Y) = flatMat X * flatMat Y := by
  ext a b
  simp [flatMat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Flattening maps the identity to the identity. -/
theorem flatMat_one {d : Type*} [DecidableEq d] :
    flatMat (1 : Matrix d d (Matrix (Fin ℓ) (Fin ℓ) K)) = 1 := by
  ext ⟨a, b⟩ ⟨c, e⟩
  by_cases h : a = c
  · subst h; simp [flatMat, Matrix.one_apply]
  · simp [flatMat, h]

/-- A square matrix of matrices whose flattening is invertible is invertible. -/
theorem isUnit_of_isUnit_flatMat {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n (Matrix (Fin ℓ) (Fin ℓ) K)} (h : IsUnit (flatMat M)) : IsUnit M := by
  have := h.map (Matrix.compRingEquiv n (Fin ℓ) K).symm
  rwa [show flatMat M = Matrix.compRingEquiv n (Fin ℓ) K M from rfl,
    RingEquiv.symm_apply_apply] at this

/-- If `P X = I` and `Y Q = I` then `X Y` has rank the inner size. -/
theorem rank_mul_eq_of_inverses {p q d : Type*} [Fintype p] [Fintype q] [Fintype d]
    [DecidableEq d] (X : Matrix p d K) (Y : Matrix d q K) (P : Matrix d p K) (Q : Matrix q d K)
    (hP : P * X = 1) (hQ : Y * Q = 1) : (X * Y).rank = Fintype.card d := by
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width X)) ?_
  calc Fintype.card d = (1 : Matrix d d K).rank := (Matrix.rank_one).symm
    _ = (P * (X * Y) * Q).rank := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one, hP]
    _ ≤ (P * (X * Y)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (X * Y).rank := Matrix.rank_mul_le_right _ _

end Flat

section Reindex

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] {m n : Type*}

/-- Reindexing commutes with evaluating a pencil in a division ring. -/
theorem evalPencil_reindex {E : Type*} [DivisionRing E] [Algebra k E] {m' n' : Type*}
    (e : m ≃ m') (e' : n ≃ n') (B : Option ι → Matrix m n k) (X : ι → E) :
    evalPencil (fun j => reindex e e' (B j)) X = reindex e e' (evalPencil B X) := by
  ext a b
  simp [evalPencil]

/-- Reindexing commutes with evaluating a pencil in a ring. -/
theorem evalPencilR_reindex {R : Type*} [Ring R] [Algebra k R] {m' n' : Type*}
    (e : m ≃ m') (e' : n ≃ n') (B : Option ι → Matrix m n k) (X : ι → R) :
    evalPencilR (fun j => reindex e e' (B j)) X = reindex e e' (evalPencilR B X) := by
  ext a b
  simp [evalPencilR_apply]

/-- A square matrix whose reindexing is invertible is invertible. -/
theorem isUnit_of_isUnit_reindex {S : Type*} [Semiring S] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {M : Matrix m m S} (h : IsUnit (reindex e e M)) :
    IsUnit M := by
  have := h.map (reindexRingEquiv S e).symm
  rwa [show reindex e e M = reindexRingEquiv S e M from rfl, RingEquiv.symm_apply_apply] at this

end Reindex

end Counting
