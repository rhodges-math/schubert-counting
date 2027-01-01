module

public import SchubertCounting.Paper.CountingFixedJoinProductTableSpec
public import SchubertCounting.Paper.CountingFixedJoinZeroPencilCode
public import SchubertCounting.Paper.CountingFixedJoinProductInitial

/-! # Correctness of the numbered affine packet and the zero-cost pencil -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix FPLinearAlgebra CanonFP LinearProgramming
open scoped Kronecker

variable (F : FieldCode)
variable {z : List Bool} {l r s hX hY : ℕ}

/-- The affine packet stores the constant coefficient, then the two groups in order. -/
def productAffineLetterEnum (l r : ℕ) : Fin (l + r + 1) ≃ Option (Fin l ⊕ Fin r) :=
  (finSuccEquiv (l + r)).trans (Equiv.optionCongr finSumFinEquiv.symm)

/-- The first coefficient of the affine packet is the constant one. -/
@[simp] theorem productAffineLetterEnum_zero (l r : ℕ) :
    productAffineLetterEnum l r 0 = none := by
  simp [productAffineLetterEnum, Equiv.optionCongr_apply]

/-- The later coefficients of the affine packet are the letters of the two groups, in order. -/
@[simp] theorem productAffineLetterEnum_succ (k : Fin l ⊕ Fin r) :
    productAffineLetterEnum l r (finSumFinEquiv k).succ = some k := by
  unfold productAffineLetterEnum
  rw [Equiv.trans_apply, finSuccEquiv_succ]
  change some (finSumFinEquiv.symm (finSumFinEquiv k)) = some k
  rw [Equiv.symm_apply_apply]

/-- The row-major code of the numbered coefficient matrices of an affine pencil. -/
def productAffineCode (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z)) : List Bool :=
  FPNormRank.subCode F z (l + r + 1) s (C ∘ productAffineLetterEnum l r)

/-- The scalar components of an observation row or right-hand column, in order. -/
def productVectorCode (u : Fin s → F.K z) : List Bool :=
  F.vecEnc z (extZero u) s

/-- Entry `i` of a vector code is the code of `u i`. -/
theorem productVectorCode_entry (u : Fin s → F.K z) (i : Fin s) :
    F.blk z (productVectorCode F u) i.val = F.enc z (u i) := by
  change blockOf (F.w z) (F.vecEnc z (extZero u) s) i.val = _
  rw [F.blockOf_vecEnc z _ i.isLt]
  simp [extZero, i.isLt]

/-- Consecutive row packets for the shared full-square evaluation. -/
def productRowsCode (rows : List (Fin s → F.K z)) : List Bool :=
  (List.range rows.length).flatMap fun i => productVectorCode F (rows[i]?.getD 0)

/-- Row `i` of a list-of-rows code is the vector code of that row. -/
theorem productRowsCode_row (rows : List (Fin s → F.K z)) (i : Fin rows.length) :
    blockOf (s * F.w z) (productRowsCode F rows) i.val = productVectorCode F rows[i.val] := by
  unfold productRowsCode
  have hLen (j : ℕ) : (productVectorCode F (rows[j]?.getD 0)).length = s * F.w z :=
    F.length_vecEnc _ _ _
  rw [blockOf_flatMap hLen _ _ i.isLt, List.getElem?_eq_getElem i.isLt, Option.getD_some]

/-- Reading one affine coefficient returns exactly the field code in the numbered packet. -/
theorem affineCoefficientS_productAffineCode
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (k : Fin (l + r + 1)) (i j : Fin s) :
    affineCoefficientS F z (productAffineCode F C) s k.val i.val j.val =
      F.enc z (C (productAffineLetterEnum l r k) i j) :=
  baseTupleEntryS_subCode F (C ∘ productAffineLetterEnum l r) k i j

/-- The lexicographic enum uses the same row-major convention as the executable matrices. -/
theorem coefficientProductIndex_pair {m n : ℕ} {A B : Type*} (e : Fin m ≃ A) (f : Fin n ≃ B)
    (i : Fin m) (j : Fin n) :
    coefficientProductIndex e f (finProdFinEquiv (i, j)) = (e i, f j) := by
  unfold coefficientProductIndex
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The row-major index of a pair. -/
theorem productFinIndex_val {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val = i.val * n + j.val := by
  change j.val + n * i.val = _
  ac_rfl

/-- Number the outer coefficient and the two inner tensor indices. -/
def productPencilIndex (s hX hY : ℕ) (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) :
    Fin (s * (x.size hX * y.size hY)) ≃ Fin s × ProductJoinIndex hX hY (x, y) :=
  coefficientProductIndex (Equiv.refl (Fin s)) (productJoinIndexEnum (x, y))

private theorem productLetterEntryS_code
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r))
    (k : Fin (l + r + 1)) (i j : Fin (x.size hX)) (a c : Fin (y.size hY)) :
    productLetterEntryS F z (FPNormRank.subCode F z l hX TX) (FPNormRank.subCode F z r hY TY)
      (productShapeOf (l := l) (r := r) eX eY) x.codeIndex y.codeIndex k.val
      (i.val * y.size hY + a.val) (j.val * y.size hY + c.val) =
      F.enc z (productJoinLetter TX TY eX eY (x, y) (productAffineLetterEnum l r k)
        (x.finIndex hX i, y.finIndex hY a) (x.finIndex hX j, y.finIndex hY c)) := by
  have hi := FieldCode.div_mod_pos (a := i.val) a.isLt
  have hj := FieldCode.div_mod_pos (a := j.val) c.isLt
  have hXeq : x.finIndex hX i = x.finIndex hX j ↔ i.val = j.val :=
    ⟨fun h => congrArg Fin.val ((x.finIndex hX).injective h), fun h =>
        congrArg (x.finIndex hX) (Fin.ext h)⟩
  have hYeq : y.finIndex hY a = y.finIndex hY c ↔ a.val = c.val :=
    ⟨fun h => congrArg Fin.val ((y.finIndex hY).injective h), fun h =>
        congrArg (y.finIndex hY) (Fin.ext h)⟩
  simp only [productLetterEntryS, productShapeOf, joinPointSizeS_eq, hi.1, hi.2, hj.1, hj.2]
  refine Fin.cases ?_ (fun f => ?_) k
  · simp only [Fin.val_zero, ite_true, productAffineLetterEnum_zero, productJoinLetter,
      Matrix.one_apply]
    have h : i.val * y.size hY + a.val = j.val * y.size hY + c.val ↔
        (x.finIndex hX i, y.finIndex hY a) = (x.finIndex hX j, y.finIndex hY c) := by
      rw [Prod.mk.injEq, hXeq, hYeq]
      exact ⟨fun e => ⟨hi.1.symm.trans ((congrArg (· / y.size hY) e).trans hj.1),
        hi.2.symm.trans ((congrArg (· % y.size hY) e).trans hj.2)⟩,
        fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
    rw [if_congr h rfl rfl]
    split_ifs <;> simp only [F.one_eq, F.zero_eq]
  · obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective f
    cases w with
    | inl f =>
      have hf : f.val + 1 ≤ l := f.isLt
      rw [productAffineLetterEnum_succ (Sum.inl f : Fin l ⊕ Fin r)]
      simp only [finSumFinEquiv_apply_left, Fin.val_succ, Fin.val_castAdd, Nat.succ_ne_zero,
        ite_false, hf, ite_true, productJoinLetter,
        Matrix.kronecker_apply, Matrix.one_apply, hYeq]
      by_cases h : a.val = c.val
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
        simpa only [Fin.val_succ, finSuccEquiv_succ, Equiv.symm_apply_apply] using
          joinTupleEntryS_enc F TX (baseTupleEntryS_subCode F TX) eX x f.succ
            (x.finIndex hX i) (x.finIndex hX j)
      · rw [ite_eq_right h, ite_eq_right h, mul_zero, F.zero_eq]
    | inr f =>
      have hf : ¬ l + f.val + 1 ≤ l := by omega
      have hs : l + f.val + 1 - l = f.val + 1 := by omega
      rw [productAffineLetterEnum_succ (Sum.inr f : Fin l ⊕ Fin r)]
      simp only [finSumFinEquiv_apply_right, Fin.val_succ, Fin.val_natAdd, Nat.succ_ne_zero,
        ite_false, hf, hs, productJoinLetter,
        Matrix.kronecker_apply, Matrix.one_apply, hXeq]
      by_cases h : i.val = j.val
      · rw [ite_eq_left h, ite_eq_left h, one_mul]
        simpa only [Fin.val_succ, finSuccEquiv_succ, Equiv.symm_apply_apply] using
          joinTupleEntryS_enc F TY (baseTupleEntryS_subCode F TY) eY y f.succ
            (y.finIndex hY a) (y.finIndex hY c)
      · rw [ite_eq_right h, ite_eq_right h, zero_mul, F.zero_eq]

private theorem productPencilEntryS_code
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r))
    (i j : Fin (s * (x.size hX * y.size hY))) :
    productPencilEntryS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
      (FPNormRank.subCode F z r hY TY) (productShapeOf (l := l) (r := r) eX eY) s x.codeIndex
          y.codeIndex i.val j.val =
      F.enc z (productJoinPencil C TX TY eX eY (x, y)
        (productPencilIndex s hX hY x y i) (productPencilIndex s hX hY x y j)) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective c
  have hi := FieldCode.div_mod_pos (a := i.val) (finProdFinEquiv (a, b)).isLt
  have hj := FieldCode.div_mod_pos (a := j.val) (finProdFinEquiv (c, d)).isLt
  let t (k : Option (Fin l ⊕ Fin r)) : F.K z :=
    C k i j * productJoinLetter TX TY eX eY (x, y) k
      (x.finIndex hX a, y.finIndex hY b) (x.finIndex hX c, y.finIndex hY d)
  let f (k : ℕ) : F.K z := if hk : k < l + r + 1 then t (productAffineLetterEnum l r ⟨k, hk⟩) else 0
  unfold productPencilEntryS productPencilIndex productJoinIndexEnum productJoinPencil tensMat
  simp only [productShapeOf, joinPointSizeS_eq, coefficientProductIndex_pair, Equiv.refl_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [productFinIndex_val i, productFinIndex_val j, hi.1, hi.2, hj.1, hj.2]
  rw [productFinIndex_val a, productFinIndex_val c]
  let g (k : ℕ) := F.mul z (affineCoefficientS F z (productAffineCode F C) s k i.val j.val)
    (productLetterEntryS F z (FPNormRank.subCode F z l hX TX) (FPNormRank.subCode F z r hY TY)
      (productShapeOf (l := l) (r := r) eX eY) x.codeIndex y.codeIndex k (a.val * y.size hY + b.val)
        (c.val * y.size hY + d.val))
  have h := F.sumC_enc z (g := g) (h := f) (k := l + r + 1) fun k hk => by
    dsimp only [g]
    rw [affineCoefficientS_productAffineCode F C ⟨k, hk⟩, productLetterEntryS_code F TX TY eX eY x y
      ⟨k, hk⟩ a c b d, F.mul_enc]
    simp only [f, dite_eq_left hk, t]
  refine h.trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  apply congrArg (F.enc z)
  calc
    (∑ k : Fin (l + r + 1), f k.val) = ∑ k : Fin (l + r + 1), t (productAffineLetterEnum l r k) :=
      Finset.sum_congr rfl fun k _ => dite_eq_left k.isLt
    _ = ∑ k : Option (Fin l ⊕ Fin r), t k := (productAffineLetterEnum l r).sum_comp t

/-- The executable pencil is the typed tensor pencil, with its indices in packet order. -/
theorem productZeroPencilS_enc
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint (Fin l)) (y : JoinPoint (Fin r)) :
    productZeroPencilS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
      (FPNormRank.subCode F z r hY TY) (productShapeOf (l := l) (r := r) eX eY) s
          x.codeIndex y.codeIndex =
      congruenceMatrixCode (productPencilIndex s hX hY x y) (productPencilIndex s hX hY x y)
        (productJoinPencil C TX TY eX eY (x, y)) := by
  unfold productZeroPencilS squareEntriesS congruenceMatrixCode FieldCode.matEnc
  simp only [productShapeOf, joinPointSizeS_eq]
  let m := s * (x.size hX * y.size hY)
  refine List.flatMap_congr fun t ht => ?_
  have ht' : t < m * m := List.mem_range.mp ht
  have hm : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht'
  let i : Fin m := ⟨t / m, (Nat.div_lt_iff_lt_mul hm).mpr ht'⟩
  let j : Fin m := ⟨t % m, Nat.mod_lt t hm⟩
  have h := productPencilEntryS_code F C TX TY eX eY x y i j
  refine (congrArg (fitTo (F.w z)) h).trans ?_
  change _ = F.enc z (padRect _ i.val j.val)
  rw [fitTo_of_length (F.length_enc _ _)]
  have hb : i.val < s * (x.size hX * y.size hY) ∧ j.val < s * (x.size hX * y.size hY) :=
    ⟨i.isLt, j.isLt⟩
  have hi : (⟨i.val, hb.1⟩ : Fin (s * (x.size hX * y.size hY))) = i := Fin.ext rfl
  have hj : (⟨j.val, hb.2⟩ : Fin (s * (x.size hX * y.size hY))) = j := Fin.ext rfl
  simp only [padRect, dite_eq_left hb, Matrix.submatrix_apply, hi, hj]

private theorem squareFullS_decide (m : ℕ) (A : ℕ → ℕ → F.K z) :
    decide (F.rowStartS z (F.gjRunS z m m (F.matEnc z A m m)) m m m = m) =
      decide (rowStart (gjRun m m A) m m = m) := by
  simp only [F.gjRunS_matEnc, F.rowStartS_matEnc le_rfl]

/-- The program's initial Gauss–Jordan fullness test is the typed test. -/
theorem productZeroBaseFullS_enc
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z))
    (TX : Fin l → Matrix (Fin hX) (Fin hX) (F.K z))
    (TY : Fin r → Matrix (Fin hY) (Fin hY) (F.K z))
    (eX : Fin hX) (eY : Fin hY) :
    productZeroBaseFullS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
      (FPNormRank.subCode F z r hY TY) (productShapeOf (l := l) (r := r) eX eY) s =
          productBaseFull C TX TY eX eY := by
  unfold productZeroBaseFullS productBaseFull squareFull
  change decide (F.rowStartS z (F.gjRunS z _ _
    (productZeroPencilS F z (productAffineCode F C) (FPNormRank.subCode F z l hX TX)
      (FPNormRank.subCode F z r hY TY) (productShapeOf (l := l) (r := r) eX eY) s
      (JoinPoint.base (ι := Fin l)).codeIndex (JoinPoint.base (ι := Fin r)).codeIndex)) _ _ _ = _) =
          _
  rw [productZeroPencilS_enc F C TX TY eX eY .base .base]
  let e := productPencilIndex s hX hY (JoinPoint.base (ι := Fin l)) (JoinPoint.base (ι := Fin r))
  exact squareFullS_decide F (s * (hX * hY))
    (padRect ((productJoinPencil C TX TY eX eY (.base, .base)).submatrix e e))

end Counting.FixedJoin