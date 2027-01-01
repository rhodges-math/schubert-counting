module

public import SchubertCounting.Paper.CountingPrimeExprMat
public import SchubertCounting.Paper.CountingLatticeWord

/-!
# The anchor generators as matrices of computations

The anchor generators `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` are the columns of the matrix
`wordMat H⁻¹ A Σ w` (`Counting.anchorGen_eq_wordMat`); over a commutative ring this matrix is
`𝒰_w H⁻¹ Σ` with the product `segProd` of the product bounds (`Counting.wordMat_eq_segProd`).
Given computations of `H⁻¹`, the matrix is a matrix of computations (`Counting.wordExprM`) whose
values in any ring are the same products of values (`Counting.eval_wordExprM`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Word

variable {R : Type*} [Ring R] {ι κ F : Type*} [Fintype ι] [DecidableEq ι]

/-- `(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) M₀` for the word `w = f_1 ⋯ f_r`. -/
def wordMat (Hi : Matrix ι ι R) (A : F → Matrix ι ι R) (w : List F) (M₀ : Matrix ι κ R) :
    Matrix ι κ R :=
  w.foldl (fun M f => Hi * (A f * M)) M₀

/-- The anchor generators are the columns of `wordMat H⁻¹ A (H⁻¹ Σ)`. -/
theorem anchorGen_eq_wordMat {k : Type} [Field k] {r s : ℕ} {G : Type}
    (P : OptData k r s G) (Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) (w : List G)
    (j : Fin s) :
    P.anchorGen Hi w j = fun i => wordMat Hi (P.rawMat k) w (Hi * P.sigmaMat) i j := by
  unfold OptData.anchorGen wordMat
  suffices h : ∀ (M : Matrix (Fin s) (Fin s) (Laur (SkewD k r))),
      w.foldl (fun v f => Hi *ᵥ (P.rawMat k f *ᵥ v)) (fun i => M i j) =
        fun i => w.foldl (fun M f => Hi * (P.rawMat k f * M)) M i j from h _
  induction w with
  | nil => intro M; rfl
  | cons f w ih =>
    intro M
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1

/-- Products of a word as `segProd`, over a commutative ring. -/
theorem wordMat_eq_segProd {K : Type*} [CommRing K] (Hi : Matrix ι ι K) (A : F → Matrix ι ι K)
    (w : List F) (M₀ : Matrix ι κ K) :
    wordMat Hi A w M₀ = segProd (fun f => Hi * A f) w 0 w.length * M₀ := by
  induction w using List.reverseRecOn generalizing M₀ with
  | nil => simp [wordMat, segProd]
  | append_singleton w f ih =>
    have hseg : ∀ m, m ≤ w.length →
        segProd (fun f => Hi * A f) (w ++ [f]) 0 m = segProd (fun f => Hi * A f) w 0 m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [segProd]
        rw [ihm (by omega)]
        congr 1
        have h1 : m < (w ++ [f]).length := by simp; omega
        have h2 : m < w.length := by omega
        simp only [uAt, zero_add, h1, h2, ↓reduceDIte]
        congr 1
        simp [List.getElem_append_left h2]
    rw [wordMat, List.foldl_append, List.foldl_cons, List.foldl_nil, ← wordMat, ih,
      List.length_append, List.length_singleton]
    simp only [segProd, zero_add]
    rw [hseg _ le_rfl]
    simp only [uAt, List.length_append, List.length_singleton, lt_add_iff_pos_right,
      zero_lt_one, ↓reduceDIte]
    simp [Matrix.mul_assoc]

end Word

section Expr

variable {K : Type*} [Field K] {r : ℕ} {R : Type*} [Ring R] (c : K →+* R)
  (X : Option (Fin r) → R) {s : ℕ} {F : Type*}

/-- `wordMat` on matrices of computations. -/
noncomputable def wordExprM (Hie : Matrix (Fin s) (Fin s) (RatExpr K (Option (Fin r))))
    (Ae : F → Matrix (Fin s) (Fin s) (RatExpr K (Option (Fin r)))) (w : List F)
    (M₀ : Matrix (Fin s) (Fin s) (RatExpr K (Option (Fin r)))) :
    Matrix (Fin s) (Fin s) (RatExpr K (Option (Fin r))) :=
  w.foldl (fun M f => exprMul Hie (exprMul (Ae f) M)) M₀

/-- **Values of `wordMat` on computations** are `wordMat` of the values. -/
theorem eval_wordExprM {Hie : Matrix (Fin s) (Fin s) (RatExpr K (Option (Fin r)))}
    {Ae : F → Matrix (Fin s) (Fin s) (RatExpr K (Option (Fin r)))}
    {M₀e : Matrix (Fin s) (Fin s) (RatExpr K (Option (Fin r)))} {Hi : Matrix (Fin s) (Fin s) R}
    {A : F → Matrix (Fin s) (Fin s) R} {M₀ : Matrix (Fin s) (Fin s) R}
    (hH : ∀ i j, (Hie i j).Eval c X (Hi i j)) (hA : ∀ f i j, (Ae f i j).Eval c X (A f i j))
    (w : List F) (h₀ : ∀ i j, (M₀e i j).Eval c X (M₀ i j)) (i j : Fin s) :
    (wordExprM Hie Ae w M₀e i j).Eval c X (wordMat Hi A w M₀ i j) := by
  induction w generalizing M₀e M₀ with
  | nil => exact h₀ i j
  | cons f w ih =>
    exact ih (fun i j => eval_exprMul c X hH (eval_exprMul c X (hA f) h₀) i j)

end Expr

end Counting
