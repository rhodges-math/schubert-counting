module

public import SchubertCounting.Paper.CountingCoeffPathRows
public import SchubertCounting.Paper.CountingDetOrder
public import SchubertCounting.SkewFields.LetterRankOuter

/-! # Opposite coefficients and opposite transposition over Laurent fields -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields MulOpposite

section Series

variable (D : Type*) [DivisionRing D]

/-- Taking opposite coefficients reverses Laurent multiplication and keeps the exponents. -/
noncomputable def laurOpp : (Laur D)ᵐᵒᵖ ≃+* Laur Dᵐᵒᵖ where
  toFun x := MNSeries.mapCoeffAdd (opAddEquiv : D ≃+ Dᵐᵒᵖ).toAddMonoidHom (unop x)
  invFun x := op (MNSeries.mapCoeffAdd (opAddEquiv : D ≃+ Dᵐᵒᵖ).symm.toAddMonoidHom x)
  left_inv x := unop_injective (laur_ext fun _ => rfl)
  right_inv x := laur_ext fun _ => rfl
  map_add' x y := laur_ext fun _ => rfl
  map_mul' x y := by
    let f : D →+ Dᵐᵒᵖ := (opAddEquiv : D ≃+ Dᵐᵒᵖ).toAddMonoidHom
    refine MNSeries.ext (funext fun g => ?_)
    change f ((unop y * unop x).coeff g) =
      (MNSeries.mapCoeffAdd f (unop x) * MNSeries.mapCoeffAdd f (unop y)).coeff g
    rw [MNSeries.coeff_mul, MNSeries.coeff_mul_right,
      f.map_finsum (MNSeries.finite_mulTerms (unop y) (unop x) g)]
    refine finsum_congr fun i => ?_
    change op ((unop y).coeff i * (unop x).coeff (i⁻¹ * g)) =
      op ((unop x).coeff (g * i⁻¹)) * op ((unop y).coeff i)
    rw [← op_mul, mul_comm i⁻¹ g]

variable {D}

/-- The coefficient at a fixed exponent is carried to its opposite. -/
@[simp] theorem coeff_laurOpp (x : Laur D) (i : ℤ) :
    coeffL (laurOpp D (op x)) i = op (coeffL x i) := rfl

/-- Opposite coefficients preserve the order of a Laurent series. -/
@[simp] theorem ordL_laurOpp (x : Laur D) : ordL (laurOpp D (op x)) = ordL x := by
  by_cases hx : x = 0
  · subst x
    simp [ordL]
  · have hy (h : laurOpp D (op x) = 0) : False :=
      hx (op_injective ((laurOpp D).injective (h.trans (map_zero (laurOpp D)).symm)))
    rw [ordL_of_ne hy, ordL_of_ne hx]
    congr 1
    apply ordZ_eq
    · intro j hj
      rw [coeff_laurOpp, coeffL_lt_ordZ hj, op_zero]
    · intro h
      rw [coeff_laurOpp] at h
      exact coeffL_ordZ hx (op_injective (h.trans op_zero.symm))

/-- The central powers of the Laurent variable are identical in the opposite ring. -/
@[simp] theorem laurOpp_piPow (j : ℤ) :
    laurOpp D (op (piPow j : Laur D)) = (piPow j : Laur Dᵐᵒᵖ) := by
  refine laur_ext fun i => ?_
  rw [coeff_laurOpp, coeffL_piPow, coeffL_piPow]
  split_ifs <;> rfl

end Series

section Matrix

variable {D m n p : Type*} [DivisionRing D]

/-- Transpose a Laurent matrix and take opposite coefficients. -/
noncomputable def reverseLaur (A : Matrix m n (Laur D)) : Matrix n m (Laur Dᵐᵒᵖ) :=
  (opTr A).map (laurOpp D)

/-- Recover the unreversed Laurent matrix. -/
noncomputable def unreverseLaur (A : Matrix n m (Laur Dᵐᵒᵖ)) : Matrix m n (Laur D) :=
  Matrix.of fun i j => unop ((laurOpp D).symm (A j i))

/-- Opposite transposition after its inverse recovers the matrix. -/
@[simp] theorem reverseLaur_unreverseLaur (A : Matrix n m (Laur Dᵐᵒᵖ)) :
    reverseLaur (unreverseLaur A) = A := by
  refine Matrix.ext fun i j => ?_
  change laurOpp D (op (unop ((laurOpp D).symm (A i j)))) = A i j
  rw [op_unop, RingEquiv.apply_symm_apply]

/-- Applying the inverse to the opposite transpose recovers the matrix. -/
@[simp] theorem unreverseLaur_reverseLaur (A : Matrix m n (Laur D)) :
    unreverseLaur (reverseLaur A) = A := by
  refine Matrix.ext fun i j => ?_
  change unop ((laurOpp D).symm (laurOpp D (op (A i j)))) = A i j
  rw [RingEquiv.symm_apply_apply, unop_op]

/-- Opposite transposition is injective. -/
theorem reverseLaur_injective :
    Function.Injective (reverseLaur (D := D) (m := m) (n := n)) :=
  Function.LeftInverse.injective unreverseLaur_reverseLaur

/-- Opposite Laurent transposition reverses the order of matrix multiplication. -/
@[simp] theorem reverseLaur_mul [Fintype n] (A : Matrix m n (Laur D)) (B : Matrix n p (Laur D)) :
    reverseLaur (A * B) = reverseLaur B * reverseLaur A := by
  unfold reverseLaur
  rw [opTr_mul, Matrix.map_mul]

/-- Opposite Laurent transposition preserves integrality entry by entry. -/
@[simp] theorem reverseLaur_int (A : Matrix m n (Laur D)) :
    IsIntMat (reverseLaur A) ↔ IsIntMat A := by
  constructor
  · intro h i j k hk
    have h' := h j i k hk
    change op (coeffL (A i j) k) = 0 at h'
    exact op_injective (h'.trans op_zero.symm)
  · intro h i j k hk
    change op (coeffL (A j i) k) = 0
    rw [h j i k hk, op_zero]

variable [DecidableEq n]

/-- Opposite Laurent transposition fixes the diagonal of prescribed uniformizer powers. -/
@[simp] theorem reverseLaur_diag (μ : n → ℤ) :
    reverseLaur (diagonal fun i => (piPow (μ i) : Laur D)) =
      diagonal fun i => (piPow (μ i) : Laur Dᵐᵒᵖ) := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst j
    simp [reverseLaur, opTr]
  · simp [reverseLaur, opTr, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- Opposite Laurent transposition preserves the identity matrix. -/
@[simp] theorem reverseLaur_one :
    reverseLaur (1 : Matrix n n (Laur D)) = 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst j
    simp [reverseLaur, opTr]
  · simp [reverseLaur, opTr, h, Ne.symm h]

variable [Fintype n]

/-- Opposite Laurent transposition preserves invertibility. -/
@[simp] theorem reverseLaur_isUnit (A : Matrix n n (Laur D)) :
    IsUnit (reverseLaur A) ↔ IsUnit A := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨⟨A, unreverseLaur (X⁻¹).val, ?_, ?_⟩, rfl⟩
    · apply reverseLaur_injective
      rw [reverseLaur_mul, reverseLaur_unreverseLaur, reverseLaur_one, ← hX, X.inv_mul]
    · apply reverseLaur_injective
      rw [reverseLaur_mul, reverseLaur_unreverseLaur, reverseLaur_one, ← hX, X.mul_inv]
  · rintro ⟨X, rfl⟩
    refine ⟨⟨reverseLaur X.val, reverseLaur (X⁻¹).val, ?_, ?_⟩, rfl⟩
    · rw [← reverseLaur_mul, X.inv_mul, reverseLaur_one]
    · rw [← reverseLaur_mul, X.mul_inv, reverseLaur_one]

/-- An integral inverse remains integral after opposite transposition. -/
theorem reverseLaur_intUnit {A : Matrix n n (Laur D)} (hA : IsIntUnit A) :
    IsIntUnit (reverseLaur A) := by
  obtain ⟨hI, B, hB, hAB, hBA⟩ := hA
  refine ⟨(reverseLaur_int _).mpr hI, reverseLaur B, (reverseLaur_int _).mpr hB, ?_, ?_⟩
  · rw [← reverseLaur_mul, hBA, reverseLaur_one]
  · rw [← reverseLaur_mul, hAB, reverseLaur_one]

/-- A determinant-order certificate transposes by reversing the two integral basis changes. -/
theorem reverseLaur_ord {A : Matrix n n (Laur D)} {j : ℤ} (hA : IsOrdDet A j) :
    IsOrdDet (reverseLaur A) j := by
  obtain ⟨P, Q, μ, hP, hQ, hEq, hμ⟩ := hA
  refine ⟨reverseLaur Q, reverseLaur P, μ, reverseLaur_intUnit hQ, reverseLaur_intUnit hP, ?_, hμ⟩
  rw [hEq]
  simp only [reverseLaur_mul, reverseLaur_diag, Matrix.mul_assoc]

/-- The determinant order, including infinite order, is unchanged by opposite transposition. -/
@[simp] theorem detOrder_reverseLaur (A : Matrix n n (Laur D)) :
    detOrder (reverseLaur A) = detOrder A := by
  by_cases hA : IsUnit A
  · obtain ⟨j, hj⟩ := exists_isOrdDet hA
    rw [detOrder_eq_finite (reverseLaur_ord hj), detOrder_eq_finite hj]
  · rw [detOrder_eq_top_iff.mpr (fun h => hA ((reverseLaur_isUnit A).mp h)),
      detOrder_eq_top_iff.mpr hA]

end Matrix

end Counting.FixedJoin
