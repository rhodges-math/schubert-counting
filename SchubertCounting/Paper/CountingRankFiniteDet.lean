module

public import SchubertCounting.Paper.CountingRankFiniteRank
public import SchubertCounting.Paper.CountingRankFiniteDiag
public import SchubertCounting.Paper.CountingRankOrdAdd

/-!
# Determinant orders at generic matrices (for evaluation at generic matrices)

`Counting.genCert_det`: an invertible square `M` of computations with `orddet M = d` is
`P diag(π^{μ_i}) Q` with `P`, `Q` units over `𝒪` computed by Gaussian elimination inside the
division subring `compField a` (`exists_orddet_mem`), so their entries are computations. At the
generic matrices the flattened evaluations of `P`, `Q` have determinants of order `0` (integral
with integral inverses) and that of `diag(π^{μ_i})` has determinant `π^{ℓ ∑ μ_i}`, so the order of
the determinant of the evaluation of `M` is `ℓ d`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k : Type} [Field k] {r : ℕ}

/-- Products of matrices with coefficients in the domain have coefficients in it. -/
theorem mul_mem_serSub {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
    {W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K} {l m n : Type*} [Fintype m]
    {A : Matrix l m (Laur (SkewD k r))} {B : Matrix m n (Laur (SkewD k r))}
    (hA : ∀ i j, A i j ∈ serSub (domSub k W)) (hB : ∀ i j, B i j ∈ serSub (domSub k W))
    (i : l) (j : n) : (A * B) i j ∈ serSub (domSub k W) := by
  rw [Matrix.mul_apply]
  exact sum_mem fun c _ => mul_mem (hA i c) (hB c j)

/-- `diag(π^{μ_i})` has coefficients in the domain. -/
theorem diag_mem_serSub {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
    {W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K} {n : Type*} [DecidableEq n] (μ : n → ℤ) (i j : n) :
    (diagonal fun i => piPow (μ i) : Matrix n n (Laur (SkewD k r))) i j ∈
      serSub (domSub k W) := by
  rw [Matrix.diagonal_apply]
  split_ifs
  exacts [piPow_mem_serSub _, zero_mem _]

/-- Evaluations of integral units over `𝒪` have flattened determinant of order `0`. -/
theorem det_flat_evSerMat {K : Type} [Field K] [Algebra k K] {ℓ : ℕ}
    {W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K} {n : Type*} [Fintype n] [DecidableEq n]
    {P P' : Matrix n n (Laur (SkewD k r))} (hP : IsIntMat P) (hP' : IsIntMat P')
    (h : P * P' = 1) (hPS : ∀ i j, P i j ∈ serSub (domSub k W))
    (hP'S : ∀ i j, P' i j ∈ serSub (domSub k W)) :
    (flatMat (evSerMat W P hPS)).det ≠ 0 ∧ (flatMat (evSerMat W P hPS)).det.order = 0 := by
  have e := evSerMat_mul W hPS hP'S (mul_mem_serSub hPS hP'S)
  rw [evSerMat_congr h _ (one_mem_serSub (W := W)), evSerMat_one] at e
  refine det_order_eq_zero (Y := flatMat (evSerMat W P' hP'S)) (fun i j => ?_) (fun i j => ?_)
    (by rw [← flatMat_mul, ← e, flatMat_one])
  · exact evalSer_mem_laurInt (hP _ _) _ _ _
  · exact evalSer_mem_laurInt (hP' _ _) _ _ _

/-- **Determinant orders at generic matrices** (evaluation at generic matrices, fourth assertion).
-/
theorem genCert_det {a : Fin r → ℤ} {q : ℕ}
    (S : Matrix (Fin q) (Fin q) (RatExpr k (Option (Fin r))))
    (M : Matrix (Fin q) (Fin q) (Laur (SkewD k r)))
    (hM : ∀ i j, (S i j).Eval (constL k r) (compLetter a) (M i j)) :
    GenCert k r fun ℓ => ∀ (Mℓ : Matrix (Fin q) (Fin q) (Matrix (Fin ℓ) (Fin ℓ)
      (LaurentSeries (GenField k r ℓ)))) (d : ℤ), (∀ i j, (S i j).Eval (algebraMap k _)
        (genLetter (k := k) ℓ a) (Mℓ i j)) → IsOrdDet M d →
          (flatMat Mℓ).det ≠ 0 ∧ (flatMat Mℓ).det.order = ℓ * d := by
  by_cases hu : IsUnit M
  swap
  · exact genCert_true.mono fun _ _ _ _ _ hd => absurd hd.isUnit hu
  have hMS : ∀ i j, M i j ∈ compField a := fun i j => mem_compField_iff.mpr ⟨_, hM i j⟩
  obtain ⟨P, Q, μ, hPin, hQin, hPQ⟩ := exists_orddet_mem (piPow_mem_compField a) hu hMS
  have hPu := hPin.isIntUnit
  have hQu := hQin.isIntUnit
  obtain ⟨hPi, hPS, P', hP'i, hP'S, hP1, -⟩ := hPin
  obtain ⟨hQi, hQS, Q', hQ'i, hQ'S, hQ1, -⟩ := hQin
  refine ((genCert_forall fun i => genCert_forall fun j => genCert_eval (hM i j)).and
    (((genCert_mem_mat hPS).and (genCert_mem_mat hP'S)).and
      ((genCert_mem_mat hQS).and (genCert_mem_mat hQ'S)))).mono ?_
  rintro ℓ ⟨hev, ⟨hP, hP'⟩, hQ, hQ'⟩ Mℓ d hMℓ hd
  have hdμ : d = ∑ i, μ i := isOrdDet_unique hd ⟨P, Q, μ, hPu, hQu, hPQ, rfl⟩
  choose hx hx' using hev
  have e1 : Mℓ = evSerMat (genMatrix k r ℓ) M hx :=
    Matrix.ext fun i j => (hMℓ i j).unique (hx' i j)
  have hD := diag_mem_serSub (W := genMatrix k r ℓ) (k := k) μ
  have hPD := mul_mem_serSub hP hD
  have hPDQ := mul_mem_serSub hPD hQ
  rw [e1, evSerMat_congr hPQ hx hPDQ, evSerMat_mul _ hPD hQ, evSerMat_mul _ hP hD,
    evSerMat_diag, flatMat_mul, flatMat_mul, Matrix.det_mul, Matrix.det_mul, det_flatMat_diag]
  obtain ⟨hP0, hPo⟩ := det_flat_evSerMat hPi hP'i hP1 hP hP'
  have hQ0' := det_flat_evSerMat hQi hQ'i hQ1 hQ hQ'
  have hs0 : (HahnSeries.single ((ℓ : ℤ) * ∑ i, μ i) (1 : GenField k r ℓ) : LaurentSeries _) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  refine ⟨mul_ne_zero (mul_ne_zero hP0 hs0) hQ0'.1, ?_⟩
  rw [HahnSeries.order_mul (mul_ne_zero hP0 hs0) hQ0'.1, HahnSeries.order_mul hP0 hs0, hPo,
    hQ0'.2, HahnSeries.order_single one_ne_zero, hdμ]
  ring

end Counting
