module

public import SchubertCounting.Paper.CountingBitStep3BoundSubst
public import SchubertCounting.Paper.CountingPreserve2OutOrders

/-! # The determinant orders at `T` under one bit ((8.5), (8.6))

Let `T` satisfy the conclusion of Proposition 7.40 for the size bound `s` (`SquareTest`), with
`𝔅_F` free over `𝔅` on elements commuting with `𝔅`.

* (8.5) `bit_determinants`: `orddet A(T) ≤ orddet A_ε(T)`. With `P`, `Q` from Lemma 7.45 for
  `A`, the pencil `P A_i Q` has determinant order zero at `T`, the pencil `π^{ε_i} P A_i Q` is
  integral, so it has nonnegative determinant order, and the same two changes of basis act in
  both cases (Lemma 7.25; `bit_det_le_at`).
* (8.6) `bit_determinants_upper`: applying (8.5) to `A_ε` and `ε^* = 1 - ε` gives the pencil
  `π A`, so `orddet A_ε(T) ≤ orddet(π A(T)) = orddet A(T) + a h_*` (`bit_det_upper_at`).
* `isUnit_generic_of_tuple`: Proposition 7.40 for pencils over `𝔅(π)` in the direction
  `A(T)` invertible `⇒` `A(𝖦)` invertible (through Lemma 7.45 at `T`).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields CentralMultivar FixedJoin Preserve

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {D₀ : Type*}
  [DivisionRing D₀] {m a n s H : ℕ}

/-- The bit change (8.4) commutes with changes of basis of the coefficients. -/
theorem bitPencil_change (ε : Option (Fin m) → Bool)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (P Q : Matrix (Fin a) (Fin a) (Laur D)) :
    (fun i => P * bitPencil ε A i * Q) = bitPencil ε (fun i => P * A i * Q) := by
  funext i
  simp only [bitPencil, mul_piScaleR, piScale_mulL]

/-- The bit change keeps integral coefficients integral. -/
theorem isIntMat_bitPencil (ε : Option (Fin m) → Bool)
    {C : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} (hC : ∀ i, IsIntMat (C i)) (i : _) :
    IsIntMat (bitPencil ε C i) := fun x y =>
  isIntL_mul (isIntL_piPow (Nat.cast_nonneg _)) (hC i x y)

/-- Scaling every coefficient by `π^j` scales the evaluation at a tuple over `K`. -/
theorem tensMat_piScale (j : ℤ) (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) :
    tensMat (fun i => piScale j (A i)) (optLetter T) =
      diagonal (fun _ => piPow j) * tensMat A (optLetter T) := by
  refine Matrix.ext fun x y => ?_
  simp only [diagonal_mul, tensMat, piScale, Matrix.of_apply, Finset.mul_sum, mul_assoc]

/-- The bit change followed by the complementary bit change `1 - ε` is multiplication by `π`. -/
theorem bitPencil_compl (ε : Option (Fin m) → Bool)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) :
    bitPencil (fun i => !ε i) (bitPencil ε A) = fun i => piScale 1 (A i) := by
  funext i
  simp only [bitPencil, piScale_piScale_add]
  cases ε i <;> rfl

/-- **(8.5) at `T`.** If `A(T)` and `A_ε(T)` have determinant orders `d` and `d'`, then
`d ≤ d'`. -/
theorem bit_det_le_at {e₀ : D →+* D₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : TupleTest e₀ T s)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ha : a ≤ s)
    (ε : Option (Fin m) → Bool) {d d' : ℤ} (hd : IsOrdDet (tensMat A (optLetter T)) d)
    (hd' : IsOrdDet (tensMat (bitPencil ε A) (optLetter T)) d') : d ≤ d' := by
  obtain ⟨P, Q, hP, hQ, hN, hr⟩ := integral_normalization_at he hT A ha hd.isUnit
  obtain ⟨p, hp⟩ := exists_isOrdDet hP
  obtain ⟨q, hq⟩ := exists_isOrdDet hQ
  have h0 : IsOrdDet (tensMat (fun i => P * A i * Q) (optLetter T)) 0 :=
    isOrdDet_zero_of_red (isIntMat_tensMat hN T) (by rwa [redMat_tensMat hN])
  have e1 := isOrdDet_unique (tensMat_change_order T A hp hq hd) h0
  have h2 := tensMat_change_order T (bitPencil ε A) hp hq hd'
  rw [bitPencil_change] at h2
  have h3 := h2.nonneg (isIntMat_tensMat (isIntMat_bitPencil ε hN) T)
  linarith

/-- **(8.6) at `T`.** If `A(T)` and `A_ε(T)` have determinant orders `d` and `d'`, then
`d' ≤ d + a h_*`, where `h_*` is the size of `T`. -/
theorem bit_det_upper_at {e₀ : D →+* D₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : TupleTest e₀ T s)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ha : a ≤ s)
    (ε : Option (Fin m) → Bool) {d d' : ℤ} (hd : IsOrdDet (tensMat A (optLetter T)) d)
    (hd' : IsOrdDet (tensMat (bitPencil ε A) (optLetter T)) d') : d' ≤ d + a * n := by
  have hπ : IsOrdDet (tensMat (bitPencil (fun i => !ε i) (bitPencil ε A)) (optLetter T))
      (d + a * n) := by
    rw [bitPencil_compl, tensMat_piScale]
    have h := hd.scale 1
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_one] at h
    exact h
  exact bit_det_le_at he hT (bitPencil ε A) ha _ hd' hπ

/-- **Proposition 7.40 for pencils over `𝔅(π)`**, in the direction `T ⇒ 𝖦`: if `A(T)` is
invertible, so is `A(𝖦)`. -/
theorem isUnit_generic_of_tuple {e₀ : D →+* D₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : SquareTest e₀ T s H)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ha : a ≤ s)
    (hAT : IsUnit (tensMat A (optLetter T))) : IsUnit (genEval A H) := by
  obtain ⟨P, Q, hP, hQ, hN, hr⟩ := integral_normalization_at he hT.tuple A ha hAT
  obtain ⟨p, hp⟩ := exists_isOrdDet hP
  obtain ⟨q, hq⟩ := exists_isOrdDet hQ
  exact (normalized_order_formula_at hT ha A hp hq hN hr).1.isUnit

/-- **(8.5).** Let `A` be a pencil of size `a ≤ s` over `𝔅(π)` with `A(𝖦)` invertible. Then
`A(T)` and `A_ε(T)` are invertible (Proposition 7.40) and `orddet A(T) ≤ orddet A_ε(T)`. -/
theorem bit_determinants {e₀ : D →+* D₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : SquareTest e₀ T s H) (hH : 0 < H)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ha : a ≤ s)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) :
    IsUnit (tensMat A (optLetter T)) ∧ IsUnit (tensMat (bitPencil ε A) (optLetter T)) ∧
      detOrder (tensMat A (optLetter T)) ≤ detOrder (tensMat (bitPencil ε A) (optLetter T)) := by
  have hAT := isUnit_tuple_of_generic he hT hH A ha hA
  have hA'T := isUnit_tuple_of_generic he hT hH _ ha (bit_subst ε hA).1
  obtain ⟨d, hd⟩ := exists_isOrdDet hAT
  obtain ⟨d', hd'⟩ := exists_isOrdDet hA'T
  refine ⟨hAT, hA'T, ?_⟩
  rw [detOrder_eq_finite hd, detOrder_eq_finite hd']
  exact_mod_cast bit_det_le_at he hT.tuple A ha ε hd hd'

/-- **(8.6).** Under the hypotheses of (8.5), with `ε^* = 1 - ε`:
`orddet A_ε(T) ≤ orddet(π A(T)) = orddet A(T) + a h_*`. -/
theorem bit_determinants_upper {e₀ : D →+* D₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : SquareTest e₀ T s H) (hH : 0 < H)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ha : a ≤ s)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) :
    detOrder (tensMat (bitPencil ε A) (optLetter T)) ≤
        detOrder (tensMat (bitPencil (fun i => !ε i) (bitPencil ε A)) (optLetter T)) ∧
      bitPencil (fun i => !ε i) (bitPencil ε A) = (fun i => piScale 1 (A i)) ∧
      detOrder (tensMat (fun i => piScale 1 (A i)) (optLetter T)) =
        detOrder (tensMat A (optLetter T)) + ((a * n : ℕ) : ℤ) := by
  obtain ⟨hAT, -, -⟩ := bit_determinants he hT hH A ha hA ε
  obtain ⟨d, hd⟩ := exists_isOrdDet hAT
  have hscale := hd.scale 1
  simp only [Fintype.card_prod, Fintype.card_fin, mul_one] at hscale
  refine ⟨(bit_determinants he hT hH (bitPencil ε A) ha (bit_subst ε hA).1 _).2.2,
    bitPencil_compl ε A, ?_⟩
  rw [tensMat_piScale, detOrder_eq_finite hscale, detOrder_eq_finite hd]
  push_cast
  rfl

end

end Counting.BitStep
