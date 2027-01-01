module

public import SchubertCounting.Paper.CountingProbePairSolvesBorder

/-! # The specialized system (8.34) and the solutions at `S_Y`

At a tuple `S` over `K` (in Lemma 8.31, `S = S_Y`) the bordered pencil of (8.32) evaluates to
`[[N(S), Q_J ⊗ Id], [P_I ⊗ Id, 0]]` (`OrderMin.tensMat_borderPencil`), the coefficient matrix of
(8.34). Its inverse, multiplied by constant rows and columns, gives the outputs `tupOut`.

* `specialized_column`: **(8.34)** and the end of the proof of Lemma 8.31 (i): if the outputs for
  the rows `(0, e_k)` are integral and those for the rows `(P_i, 0)` vanish, the block `x_J` of the
  solution of (8.34), extended by zero blocks, is an integral solution at `S`.
* `specialized_row`: the same for item (ii).
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin Preserve BitStep CentralMultivar

noncomputable section

variable {K : Type} [Field K] {m d r t n p : ℕ}

section Kron

variable {R : Type*} [CommRing R] {a b c : Type*} [Fintype b]

private theorem rankKronR_mul (A : Matrix a b R) (B : Matrix b c R) :
    rankKronR (h := p) (A * B) = rankKronR (h := p) A * rankKronR B := by
  refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
  simp only [rankKronR, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite,
    mul_zero]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

end Kron

/-- The selection matrix of an index map `J : Fin r → Fin n`: its `(j, k)` entry is `1` if
`J k = j` and `0` otherwise. -/
def selectCols (J : Fin r → Fin n) : Matrix (Fin n) (Fin r) (Laur K) :=
  Matrix.of fun j k => if J k = j then 1 else 0

private theorem mul_selectCols {a : Type*} (Q : Matrix a (Fin n) (Laur K)) (J : Fin r → Fin n) :
    Q * selectCols J = Q.submatrix id J := by
  refine Matrix.ext fun l k => ?_
  simp [selectCols, Matrix.mul_apply]

private theorem selectCols_mul {a : Type*} (P : Matrix (Fin n) a (Laur K)) (I : Fin r → Fin n) :
    (selectCols I).transpose * P = P.submatrix I id := by
  refine Matrix.ext fun k l => ?_
  simp [selectCols, Matrix.mul_apply]

private theorem isIntMat_rankKron_select (J : Fin r → Fin n) :
    IsIntMat (rankKronR (h := p) (selectCols (K := K) J)) := by
  intro i j
  simp only [rankKronR, selectCols, Matrix.of_apply]
  split_ifs
  · exact isIntL_one
  · exact isIntL_zero
  · exact isIntL_zero

private theorem isIntMat_rankKron_selectT (J : Fin r → Fin n) :
    IsIntMat (rankKronR (h := p) (selectCols (K := K) J).transpose) := by
  intro i j
  simp only [rankKronR, selectCols, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs
  · exact isIntL_one
  · exact isIntL_zero
  · exact isIntL_zero

/-- **The blocks of (8.34).** At a tuple `S`, the bordered pencil has `N(S)` in the upper left,
`κ ⊗ Id` in the upper right and `ρ ⊗ Id` in the lower left. -/
theorem tensMat_border_apply (S : Fin m → Matrix (Fin p) (Fin p) K)
    (N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)) (κ : Matrix (Fin d) (Fin r) (Laur K))
    (ρ : Matrix (Fin r) (Fin d) (Laur K)) :
    (∀ l y l' z, tensMat (OrderMin.borderPencil N κ ρ) (optLetter S) (Fin.castAdd r l, y)
        (Fin.castAdd r l', z) = tensMat N (optLetter S) (l, y) (l', z)) ∧
    (∀ l y k z, tensMat (OrderMin.borderPencil N κ ρ) (optLetter S) (Fin.castAdd r l, y)
        (Fin.natAdd d k, z) = rankKronR κ (l, y) (k, z)) ∧
    (∀ k y l z, tensMat (OrderMin.borderPencil N κ ρ) (optLetter S) (Fin.natAdd d k, y)
        (Fin.castAdd r l, z) = rankKronR ρ (k, y) (l, z)) := by
  have h := OrderMin.tensMat_borderPencil N κ ρ (optLetter S) rfl
  refine ⟨fun l y l' z => ?_, fun l y k z => ?_, fun k y l z => ?_⟩
  · simpa [OrderMin.borderIndex] using congrFun (congrFun h (Sum.inl (l, y))) (Sum.inl (l', z))
  · simpa [OrderMin.borderIndex] using congrFun (congrFun h (Sum.inl (l, y))) (Sum.inr (k, z))
  · simpa [OrderMin.borderIndex] using congrFun (congrFun h (Sum.inr (k, y))) (Sum.inl (l, z))

/-- **(8.34) and the end of the proof of Lemma 8.31 (i).** Let `N(S)` and the bordered matrix
`[[N(S), Q_J ⊗ Id], [P_I ⊗ Id, 0]]` be invertible, and let `(z_N; x_J)` be the solution of (8.34)
with right side `(η_c ⊗ Id; 0)`. If every output for a row `(0, e_k)` (the `k`-th block of `x_J`)
is integral and every output for a row `(P_i, 0)` (the `i`-th block of `(P ⊗ Id) z_N`) vanishes,
then `x_J` extended by zero blocks is an integral solution of
`(P ⊗ Id) N(S)⁻¹ (Q ⊗ Id) x = (P ⊗ Id) N(S)⁻¹ (η_c ⊗ Id)`. -/
theorem specialized_column (S : Fin m → Matrix (Fin p) (Fin p) K)
    {N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)} (hNS : IsUnit (tensMat N (optLetter S)))
    (P : Matrix (Fin t) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin n) (Laur K))
    (ηc : Fin d → Laur K) (I : Fin r → Fin t) (J : Fin r → Fin n)
    (hB : IsUnit (tensMat (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id))
      (optLetter S)))
    (hint : ∀ k, IsIntMat (tupOut (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id))
      S (Pi.single (Fin.natAdd d k) 1) (Fin.append ηc 0)))
    (hzero : ∀ i, tupOut (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)) S
      (Fin.append (P i) 0) (Fin.append ηc 0) = 0) :
    ∃ x : Matrix (Fin n × Fin p) (Fin p) (Laur K), IsIntMat x ∧
      rankKronR P * Ring.inverse (tensMat N (optLetter S)) * rankKronR Q * x =
        rankKronR P * Ring.inverse (tensMat N (optLetter S)) * repeatCol ηc := by
  obtain ⟨h11, h12, -⟩ := tensMat_border_apply S N (Q.submatrix id J) (P.submatrix I id)
  set Bs := tensMat (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)) (optLetter S)
  set NS := tensMat N (optLetter S)
  set Z := Ring.inverse Bs * repeatCol (α := Fin p) (Fin.append ηc 0) with hZ
  have hBZ : Bs * Z = repeatCol (Fin.append ηc 0) := by
    rw [hZ, ← Matrix.mul_assoc, Ring.mul_inverse_cancel _ hB, Matrix.one_mul]
  set zs : Matrix (Fin d × Fin p) (Fin p) (Laur K) :=
    Matrix.of fun lz w => Z (Fin.castAdd r lz.1, lz.2) w with hzs
  set xs : Matrix (Fin r × Fin p) (Fin p) (Laur K) :=
    Matrix.of fun kz w => Z (Fin.natAdd d kz.1, kz.2) w with hxs
  have hrow : NS * zs + rankKronR (Q.submatrix id J) * xs = repeatCol ηc := by
    refine Matrix.ext fun ⟨l, y⟩ w => ?_
    have h := congrFun (congrFun hBZ (Fin.castAdd r l, y)) w
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_add] at h
    simp only [h11, h12] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    convert h using 1
    · simp [hzs, hxs]
    · simp [repeatCol, Fin.append_left]
  have hout : ∀ (ηr : Fin (d + r) → Laur K),
      tupOut (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)) S ηr
        (Fin.append ηc 0) = repeatRow ηr * Z := by
    intro ηr
    rw [tupOut, outMat, hZ, Matrix.mul_assoc]
  have hxs : IsIntMat xs := by
    intro ⟨k, y⟩ w
    have h := hint k y w
    rw [hout] at h
    simpa [hxs, repeatRow, Matrix.mul_apply, Fintype.sum_prod_type, Pi.single_apply] using h
  have hPz : rankKronR (h := p) P * zs = 0 := by
    refine Matrix.ext fun ⟨i, y⟩ w => ?_
    have h := congrFun (congrFun (hzero i) y) w
    rw [hout, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_add] at h
    simp only [repeatRow, Matrix.of_apply, Fin.append_left, Fin.append_right] at h
    simpa [hzs, rankKronR, Matrix.mul_apply, Fintype.sum_prod_type, eq_comm] using h
  refine ⟨rankKronR (selectCols J) * xs, isIntMat_mul (isIntMat_rankKron_select J) hxs, ?_⟩
  have hQx : rankKronR (h := p) Q * (rankKronR (selectCols J) * xs) =
      repeatCol ηc - NS * zs := by
    rw [← Matrix.mul_assoc, ← rankKronR_mul, mul_selectCols, ← hrow, add_sub_cancel_left]
  have hc : rankKronR P * Ring.inverse NS * (NS * zs) = rankKronR P * zs := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (rankKronR P), Ring.inverse_mul_cancel _ hNS,
      Matrix.mul_one]
  rw [Matrix.mul_assoc _ (rankKronR Q), hQx, Matrix.mul_sub, hc, hPz, sub_zero]

/-- **The specialized row system and the end of the proof of Lemma 8.31 (ii).** Let `N(S)` and
the bordered matrix be invertible, and let `(z_N, y_I)` be the solution of
`(z_N, y_I) [[N(S), Q_J ⊗ Id], [P_I ⊗ Id, 0]] = (η_r ⊗ Id, 0)`. If every output for a column
`(0; e_k)` is integral and every output for a column `(Q_j; 0)` vanishes, then `y_I` extended by
zero blocks is an integral solution of `y (P ⊗ Id) N(S)⁻¹ (Q ⊗ Id) = (η_r ⊗ Id) N(S)⁻¹ (Q ⊗ Id)`. -/
theorem specialized_row (S : Fin m → Matrix (Fin p) (Fin p) K)
    {N : Option (Fin m) → Matrix (Fin d) (Fin d) (Laur K)} (hNS : IsUnit (tensMat N (optLetter S)))
    (P : Matrix (Fin n) (Fin d) (Laur K)) (Q : Matrix (Fin d) (Fin t) (Laur K))
    (ηr : Fin d → Laur K) (I : Fin r → Fin n) (J : Fin r → Fin t)
    (hB : IsUnit (tensMat (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id))
      (optLetter S)))
    (hint : ∀ k, IsIntMat (tupOut (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id))
      S (Fin.append ηr 0) (Pi.single (Fin.natAdd d k) 1)))
    (hzero : ∀ j, tupOut (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)) S
      (Fin.append ηr 0) (Fin.append (fun i => Q i j) 0) = 0) :
    ∃ y : Matrix (Fin p) (Fin n × Fin p) (Laur K), IsIntMat y ∧
      y * rankKronR (h := p) P * Ring.inverse (tensMat N (optLetter S)) * rankKronR Q =
        repeatRow ηr * Ring.inverse (tensMat N (optLetter S)) * rankKronR Q := by
  obtain ⟨h11, -, h21⟩ := tensMat_border_apply S N (Q.submatrix id J) (P.submatrix I id)
  set Bs := tensMat (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)) (optLetter S)
  set NS := tensMat N (optLetter S)
  set Z := repeatRow (α := Fin p) (Fin.append ηr 0) * Ring.inverse Bs with hZ
  have hZB : Z * Bs = repeatRow (Fin.append ηr 0) := by
    rw [hZ, Matrix.mul_assoc, Ring.inverse_mul_cancel _ hB, Matrix.mul_one]
  set zs : Matrix (Fin p) (Fin d × Fin p) (Laur K) :=
    Matrix.of fun w lz => Z w (Fin.castAdd r lz.1, lz.2) with hzs
  set ys : Matrix (Fin p) (Fin r × Fin p) (Laur K) :=
    Matrix.of fun w kz => Z w (Fin.natAdd d kz.1, kz.2) with hys'
  have hcol : zs * NS + ys * rankKronR (P.submatrix I id) = repeatRow ηr := by
    refine Matrix.ext fun w ⟨l, y⟩ => ?_
    have h := congrFun (congrFun hZB w) (Fin.castAdd r l, y)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_add] at h
    simp only [h11, h21] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    convert h using 1
    · simp [hzs, hys']
    · simp [repeatRow, Fin.append_left]
  have hout : ∀ (ηc : Fin (d + r) → Laur K),
      tupOut (OrderMin.borderPencil N (Q.submatrix id J) (P.submatrix I id)) S
        (Fin.append ηr 0) ηc = Z * repeatCol ηc := by
    intro ηc
    rw [tupOut, outMat, hZ]
  have hys : IsIntMat ys := by
    intro w ⟨k, y⟩
    have h := hint k w y
    rw [hout] at h
    simpa [hys', repeatCol, Matrix.mul_apply, Fintype.sum_prod_type, Pi.single_apply] using h
  have hzQ : zs * rankKronR (h := p) Q = 0 := by
    refine Matrix.ext fun w ⟨j, y⟩ => ?_
    have h := congrFun (congrFun (hzero j) w) y
    rw [hout, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_add] at h
    simp only [repeatCol, Matrix.of_apply, Fin.append_left, Fin.append_right] at h
    simpa [hzs, rankKronR, Matrix.mul_apply, Fintype.sum_prod_type] using h
  refine ⟨ys * rankKronR (selectCols I).transpose,
    isIntMat_mul hys (isIntMat_rankKron_selectT I), ?_⟩
  have hyP : ys * rankKronR (selectCols I).transpose * rankKronR (h := p) P =
      repeatRow ηr - zs * NS := by
    rw [Matrix.mul_assoc, ← rankKronR_mul, selectCols_mul, ← hcol, add_sub_cancel_left]
  rw [hyP, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc zs, Ring.mul_inverse_cancel _ hNS,
    Matrix.mul_one, hzQ, sub_zero]

end

end Counting.ProbePair
