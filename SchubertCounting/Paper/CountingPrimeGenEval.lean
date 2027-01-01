module

public import SchubertCounting.Paper.CountingRankDigitSecondExpr

/-!
# Values of the second pencil at generic first matrices

For data `A_f = π^{b_f} B_f((π^{a_i} U_i)_i)` over `𝕜`, a field `K ⊇ 𝕜` and second matrices
`Y_f ∈ Mat_h(K)`, the computations `secondExpr P Y` of `H(Y)` evaluate at the generic matrices of
size `ℓ` over `K` (the letters `U_i ↦ π^{a_i} X_i` of the evaluation at generic matrices) to
`∑_f π^{b_f} B_f((π^{a_i} X_i)_i) ⊗ Y_f` (`Counting.primeGenVal`,
`Counting.eval_secondExpr_genK`). This is the matrix whose determinant is compared with the
product bounds in the test at one prime.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

variable {K : Type} [Field K] {r ℓ : ℕ}

/-- `π⁻¹ I_ℓ` over `F_ℓ((π))`. -/
noncomputable def genPiInv : Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K r ℓ)) :=
  diagonal fun _ => HahnSeries.single (-1) 1

/-- `π I_ℓ` and `π⁻¹ I_ℓ` are mutually inverse. -/
theorem genLetter_none_genPiInv (a : Fin r → ℤ) :
    genLetter (k := K) ℓ a none * genPiInv = 1 ∧ genPiInv * genLetter (k := K) ℓ a none = 1 := by
  constructor <;>
  · rw [genLetter, genPiInv, diagonal_mul_diagonal, HahnSeries.single_mul_single, mul_one]
    norm_num

/-- The value of `π^b` at the generic matrices is `π^b I_ℓ`. -/
theorem piVal_genLetterK (a : Fin r → ℤ) (b : ℤ) :
    piVal (genLetter (k := K) ℓ a) genPiInv b = diagonal fun _ => HahnSeries.single b 1 := by
  unfold piVal
  split_ifs with hb
  · rw [genLetter, diagonal_pow]
    congr 1
    funext _
    rw [Pi.pow_apply, HahnSeries.single_pow, one_pow, nsmul_one, Int.toNat_of_nonneg hb]
  · rw [genPiInv, diagonal_pow]
    congr 1
    funext _
    rw [Pi.pow_apply, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg, mul_one,
      Int.toNat_of_nonneg (by omega), neg_neg]

variable {k : Type} [Field k] [Algebra k K] {s : ℕ} {F : Type} [Fintype F] {h : ℕ}

/-- **The generic value of `H(Y)`**: `∑_f π^{b_f} B_f((π^{a_i} X_i)_i) ⊗ Y_f`, as a matrix of
`ℓ × ℓ` blocks over `F_ℓ((π))`. -/
noncomputable def primeGenVal (P : OptData k r s F) (Y : F → Matrix (Fin h) (Fin h) K) (ℓ : ℕ) :
    Matrix (Fin s × Fin h) (Fin s × Fin h)
      (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K r ℓ))) := fun p q =>
  ∑ f, (diagonal fun _ => HahnSeries.single (P.b f) 1) *
    ncEval ((algebraMap K (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K r ℓ)))).comp
      (algebraMap k K)) (fun i => genLetter (k := K) ℓ P.a (some i)) (P.B f p.1 q.1) *
    algebraMap K (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K r ℓ))) (Y f p.2 q.2)

/-- **Values at the generic matrices**: the computations of `H(Y)` evaluate to `primeGenVal`. -/
theorem eval_secondExpr_genK (P : OptData k r s F) (Y : F → Matrix (Fin h) (Fin h) K)
    (p q : Fin s × Fin h) :
    RatExpr.Eval (algebraMap K (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K r ℓ))))
      (genLetter (k := K) ℓ P.a) (secondExpr P Y p q) (primeGenVal P Y ℓ p q) := by
  have := eval_exprSum (algebraMap K (Matrix (Fin ℓ) (Fin ℓ) (LaurentSeries (GenField K r ℓ))))
    (genLetter (k := K) ℓ P.a) _ (fun f =>
    piVal (genLetter (k := K) ℓ P.a) genPiInv (P.b f) *
      ncEval ((algebraMap K _).comp (algebraMap k K))
        (fun i => genLetter (k := K) ℓ P.a (some i)) (P.B f p.1 q.1) *
      algebraMap K _ (Y f p.2 q.2))
    (Finset.univ : Finset F).toList
    fun f _ => .mul (.mul (eval_piExpr _ (genLetter_none_genPiInv P.a).1
      (genLetter_none_genPiInv P.a).2 _) (eval_ncExpr _ _ _)) (.const _)
  rw [Finset.sum_map_toList] at this
  simp only [piVal_genLetterK] at this
  exact this

end Counting
