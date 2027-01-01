module

public import SchubertCounting.Paper.CountingPrimeChartAnc
public import SchubertCounting.Paper.CountingMembershipFPCheck
public import SchubertCounting.Ellipsoid.WordSqrt

/-! # Integer linear algebra for the label costs

The magnitude of the determinant is the square root of the Gram determinant. The Gram inverse
gives a numerator and denominator for each entry of the inverse scaled by that magnitude.
-/

@[expose] public section

namespace Counting.PrimeChart

open Complexity LinearProgramming

/-- The label code: the second component of the first component of the input pair. -/
def labelCodeOf (y : List Bool) : List Bool := pairSnd (pairFst y)

/-- The label code checked against the triple read from the input. -/
noncomputable def labelWitness (y : List Bool) : List Bool :=
  checkWord (tripOf y) (labelCodeOf y)

private theorem labelWitness_FP : labelWitness ∈ FP :=
  Cobham.appendFn_mem_FP ((hWidth_unary tripOf_mem_FP).replicate_mem_FP false)
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)

/-- The exponent matrix read from the triple and label codes. -/
noncomputable def expMatRead (y : List Bool) : ℕ → ℕ → ℤ :=
  entMat (tripOf y) (labelWitness y)

/-- A matrix query is the fixed-width entry in the code of the label. -/
theorem expMatRead_apply (y : List Bool) (i j : ℕ) :
    expMatRead y i j = entMat (tripOf y) (checkWord (tripOf y) (pairSnd (pairFst y))) i j := rfl

/-- The dimension of the exponent matrix read from the triple. -/
noncomputable def expSize (y : List Bool) : ℕ := dimW (tripOf y)

/-- The read matrix dimension is a polynomial-time unary number. -/
theorem expSize_unary {Y : List Bool → List Bool} (hY : Y ∈ FP) :
    UnaryFn fun q => expSize (Y q) := dimW_unary (mem_FP_comp (g := tripOf) hY tripOf_mem_FP)

/-- A bit bound for the entries of the exponent matrix: the number of clauses plus one. -/
noncomputable def entryBudget (y : List Bool) : ℕ := numCls (tripOf y) + 1

private theorem entryBudget_unary {Y : List Bool → List Bool} (hY : Y ∈ FP) :
    UnaryFn fun q => entryBudget (Y q) :=
  (numCls_unary (mem_FP_comp (g := tripOf) hY tripOf_mem_FP)).add (UnaryFn.const 1)

/-- A bit bound for the square root of the Gram determinant. -/
noncomputable def rootBits (y : List Bool) : ℕ :=
  inverseMinorExp (expSize y) (entryBudget y) + 1

private theorem rootBits_unary {Y : List Bool → List Bool} (hY : Y ∈ FP) :
    UnaryFn fun q => rootBits (Y q) :=
  (inverseMinorExp_unary (expSize_unary hY) (entryBudget_unary hY)).add (UnaryFn.const 1)

/-- A width for the Gram determinants, their square roots and the scaled inverse. -/
noncomputable def scaledInvWidth (y : List Bool) : ℕ :=
  inverseWordWidth (expSize y) (entryBudget y) (rootBits y)

/-- The inverse width is a polynomial-time unary number. -/
theorem scaledInvWidth_unary {Y : List Bool → List Bool} (hY : Y ∈ FP) :
    UnaryFn fun q => scaledInvWidth (Y q) :=
  inverseWordWidth_unary (expSize_unary hY) (entryBudget_unary hY) (rootBits_unary hY)

private theorem expMatRead_wordFn {Y : List Bool → List Bool} {I J : List Bool → ℕ}
    (hY : Y ∈ FP) (hi : UnaryFn I) (hj : UnaryFn J) :
    WordFn (fun q => scaledInvWidth (Y q)) fun q => expMatRead (Y q) (I q) (J q) :=
  entRead_wordFn (X := fun q => tripOf (Y q)) (Y := fun q => labelWitness (Y q))
    (scaledInvWidth_unary hY) (mem_FP_comp (g := tripOf) hY tripOf_mem_FP)
    (mem_FP_comp (g := labelWitness) hY labelWitness_FP) ((hi.mul (expSize_unary hY)).add hj)

private noncomputable def expMatCode (y : List Bool) : List Bool :=
  matStr (scaledInvWidth y) (expMatRead y) (expSize y) (expSize y)

private theorem expMatCode_FP : expMatCode ∈ FP := by
  have hd := expSize_unary id_mem_FP
  have hB := hd.comp pairFst_mem_FP
  exact matStr_mem_FP hd hd
    (expMatRead_wordFn pairFst_mem_FP (UnaryFn.index.div hB) (UnaryFn.index.mod hB))

private theorem expMatRead_abs_le (y : List Bool) (i j : ℕ) :
    |expMatRead y i j| ≤ (2 : ℤ) ^ entryBudget y :=
  abs_entMat_le _ _ _ _

/-- The Gram determinant of the exponent matrix read from the input. -/
noncomputable def gramDet (y : List Bool) : ℤ :=
  safeInverseDen (expMatRead y) (expSize y)

private theorem gramDet_wordFn : WordFn scaledInvWidth gramDet :=
  safeInverseDen_wordFn (U := entryBudget) (V := rootBits)
    (scaledInvWidth_unary id_mem_FP) (expSize_unary id_mem_FP) expMatCode_FP (fun _ => rfl)
    (fun y i _ j _ => expMatRead_abs_le y i j) (fun _ => le_rfl)

/-- The determinant magnitude read from the Gram determinant. -/
noncomputable def weightRead (y : List Bool) : ℤ :=
  Ellipsoid.sqrtW (scaledInvWidth y) (rootBits y) (gramDet y)

/-- The determinant magnitude has a polynomial-time word code. -/
theorem weightRead_wordFn : WordFn scaledInvWidth weightRead :=
  Ellipsoid.WordFn.sqrtW gramDet_wordFn (rootBits_unary id_mem_FP)

/-- The integer numerator of an entry of the inverse scaled by the determinant magnitude. -/
noncomputable def scaledNum (y : List Bool) (i j : ℕ) : ℤ :=
  safeInverseNum (expMatRead y) (expSize y) (weightRead y) i j

/-- The scaled entry of the inverse read from the integer numerator and denominator. -/
noncomputable def scaledInvRead (y : List Bool) (i j : ℕ) : ℤ :=
  Ellipsoid.tdivW (scaledInvWidth y) (scaledNum y i j) (gramDet y)

section InverseCode

attribute [local irreducible] scaledInvWidth expSize expMatRead weightRead

/-- The scaled inverse entries have polynomial-time word codes. -/
theorem scaledInvRead_wordFn {Y : List Bool → List Bool} {I J : List Bool → ℕ}
    (hY : Y ∈ FP) (hi : UnaryFn I) (hj : UnaryFn J) :
    WordFn (fun q => scaledInvWidth (Y q)) fun q => scaledInvRead (Y q) (I q) (J q) := by
  let W := fun q => scaledInvWidth (Y q)
  have hN : WordFn W (fun q => scaledNum (Y q) (I q) (J q)) := by
    unfold scaledNum
    refine safeInverseNum_wordFn (W := W) (D := fun q => expSize (Y q))
      (B := fun q => expMatRead (Y q)) (U := fun q => entryBudget (Y q))
      (V := fun q => rootBits (Y q)) (Scale := fun q => weightRead (Y q)) (X := expMatCode ∘ Y)
      (scaledInvWidth_unary hY) (expSize_unary hY) hi hj ?_ ?_ ?_ ?_ ?_
    · exact weightRead_wordFn.comp hY
    · exact mem_FP_comp (f := Y) (g := expMatCode) hY expMatCode_FP
    · exact fun _ => rfl
    · exact fun q i _ j _ => expMatRead_abs_le (Y q) i j
    · intro q
      unfold W scaledInvWidth
      rfl
  unfold scaledInvRead
  exact Ellipsoid.WordFn.tdivW (W := W) (v := fun q => scaledNum (Y q) (I q) (J q))
    (w := fun q => gramDet (Y q)) hN (gramDet_wordFn.comp hY)

end InverseCode

private theorem gramDet_pos (y : List Bool) : 0 < gramDet y :=
  safeInverseDen_pos _ _

private theorem gramDet_abs_le (y : List Bool) :
    |gramDet y| ≤ (2 : ℤ) ^ inverseMinorExp (expSize y) (entryBudget y) :=
  safeInverseDen_abs_le (fun i _ j _ => expMatRead_abs_le y i j)

private theorem weightRead_eq_sqrt (y : List Bool) :
    weightRead y = ((gramDet y).toNat.sqrt : ℤ) := by
  have hb := gramDet_abs_le y
  rw [abs_of_pos (gramDet_pos y)] at hb
  have hR : (2 : ℤ) ^ inverseMinorExp (expSize y) (entryBudget y) < 4 ^ rootBits y := by
    rw [show (4 : ℤ) ^ rootBits y = 2 ^ (2 * rootBits y) by rw [pow_mul]; norm_num]
    apply pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2)
    unfold rootBits
    omega
  apply Ellipsoid.sqrtW_eq (gramDet_pos y).le (hb.trans_lt hR)
  unfold scaledInvWidth inverseWordWidth rootBits
  omega

private theorem weightRead_abs_le (y : List Bool) :
    |weightRead y| ≤ (2 : ℤ) ^ rootBits y := by
  have hb := gramDet_abs_le y
  rw [abs_of_pos (gramDet_pos y)] at hb
  rw [weightRead_eq_sqrt, abs_of_nonneg (Int.natCast_nonneg _)]
  calc (((gramDet y).toNat.sqrt : ℕ) : ℤ) ≤ (gramDet y).toNat := by
        exact_mod_cast Nat.sqrt_le_self (gramDet y).toNat
    _ = gramDet y := Int.toNat_of_nonneg (gramDet_pos y).le
    _ ≤ _ := hb.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

private theorem scaledNum_abs_le (y : List Bool) (i j : ℕ) :
    |scaledNum y i j| ≤ (2 : ℤ) ^
      (rootBits y + expSize y + inverseMinorExp (expSize y) (entryBudget y) + entryBudget y) :=
  safeInverseNum_abs_le (fun a _ b _ => expMatRead_abs_le y a b) _ (weightRead_abs_le y) i j

private theorem scaledNum_fits (y : List Bool) (i j : ℕ) :
    Fits (scaledInvWidth y) (scaledNum y i j) := by
  apply fits_of_abs_le_two_pow (scaledNum_abs_le y i j)
  unfold scaledInvWidth inverseWordWidth
  omega

private theorem gramDet_fits (y : List Bool) : Fits (scaledInvWidth y) (gramDet y) := by
  apply fits_of_abs_le_two_pow (gramDet_abs_le y)
  unfold scaledInvWidth inverseWordWidth
  omega

/-- The inverse working width holds the determinant magnitude. -/
theorem weightRead_fits (y : List Bool) : Fits (scaledInvWidth y) (weightRead y) := by
  apply fits_of_abs_le_two_pow (weightRead_abs_le y)
  unfold scaledInvWidth inverseWordWidth
  omega

/-- The scaled inverse entry leaves room to sum a row within the working width. -/
theorem scaledInvRead_abs_le (y : List Bool) (i j : ℕ) :
    |scaledInvRead y i j| ≤ (2 : ℤ) ^ (scaledInvWidth y - expSize y - 3) := by
  rw [scaledInvRead, Ellipsoid.tdivW_eq (scaledNum_fits y i j) (gramDet_fits y)
    (ne_of_gt (gramDet_pos y))]
  refine (Ellipsoid.abs_tdiv_le _ _).trans ((scaledNum_abs_le y i j).trans ?_)
  apply pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2)
  unfold scaledInvWidth inverseWordWidth
  omega

/-- The inverse working width holds each scaled inverse entry. -/
theorem scaledInvRead_fits (y : List Bool) (i j : ℕ) :
    Fits (scaledInvWidth y) (scaledInvRead y i j) := by
  apply fits_of_abs_le_two_pow (scaledInvRead_abs_le y i j)
  unfold scaledInvWidth inverseWordWidth
  omega

/-- A nonsingular exponent matrix gives the absolute value of its determinant. -/
theorem weightRead_of_regular {y : List Bool}
    (hB : (Matrix.of fun i j : Fin (expSize y) => expMatRead y i j).det ≠ 0) :
    weightRead y =
      ((Matrix.of fun i j : Fin (expSize y) => expMatRead y i j).det.natAbs : ℤ) := by
  rw [weightRead_eq_sqrt, gramDet, safeInverseDen_of_regular _ _ hB, inverseDen_eq_det_sq]
  let d := (Matrix.of fun i j : Fin (expSize y) => expMatRead y i j).det
  change ((d ^ 2).toNat.sqrt : ℤ) = d.natAbs
  have he : d ^ 2 = (d.natAbs : ℤ) ^ 2 := by
    rw [← Int.abs_eq_natAbs]
    rcases abs_choice d with hd | hd
    · rw [hd]
    · rw [hd]
      ring
  rw [he, ← Nat.cast_pow, Int.toNat_natCast, Nat.sqrt_eq']

/-- A scaled inverse entry is the corresponding rational inverse entry multiplied by the
determinant magnitude. -/
theorem scaledInvRead_of_regular {y : List Bool}
    (hB : (Matrix.of fun i j : Fin (expSize y) => expMatRead y i j).det ≠ 0)
    (i j : Fin (expSize y)) :
    (scaledInvRead y i j : ℚ) = (weightRead y : ℚ) *
      (Matrix.of fun a b : Fin (expSize y) => (expMatRead y a b : ℚ))⁻¹ i j := by
  have hfitN := scaledNum_fits y i j
  have hfitD := gramDet_fits y
  let B : Matrix (Fin (expSize y)) (Fin (expSize y)) ℤ :=
    Matrix.of fun a b => expMatRead y a b
  let Q := B.map (Int.cast : ℤ → ℚ)
  have hQ : (Matrix.of fun a b : Fin (expSize y) => (expMatRead y a b : ℚ)) = Q := rfl
  have hdet : Q.det = (B.det : ℚ) := (Int.cast_det _).symm
  have hadj : Q.adjugate i j = (B.adjugate i j : ℚ) := by
    have h := congrFun (congrFun ((Int.castRingHom ℚ).map_adjugate B) i) j
    exact h.symm
  have hne : (B.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hA : (B.det : ℚ) * Q⁻¹ i j = B.adjugate i j := by
    rw [Matrix.inv_def, Matrix.smul_apply, hdet, hadj, Ring.inverse_eq_inv', smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hW : weightRead y = |B.det| :=
    (weightRead_of_regular hB).trans (Int.abs_eq_natAbs _).symm
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (t : ℚ) = (weightRead y : ℚ) * Q⁻¹ i j := by
    rcases abs_choice B.det with h | h
    · exact ⟨B.adjugate i j, by rw [hW, h, hA]⟩
    · exact ⟨-B.adjugate i j, by simp only [hW, h, Int.cast_neg, neg_mul, hA]⟩
  have hD : inverseDen (expMatRead y) (expSize y) ≠ 0 :=
    ne_of_gt ((inverseDen_pos_iff _ _).2 hB)
  have hq := inverseNum_div_den (expMatRead y) (expSize y) (weightRead y) hB i j
  rw [hQ, ← ht] at hq
  have hmul : inverseNum (expMatRead y) (expSize y) (weightRead y) i j =
      t * inverseDen (expMatRead y) (expSize y) := by
    exact_mod_cast (div_eq_iff (Int.cast_ne_zero.mpr hD)).mp hq
  rw [scaledInvRead, Ellipsoid.tdivW_eq hfitN hfitD (ne_of_gt (gramDet_pos y)), scaledNum, gramDet,
    safeInverseNum_of_regular _ _ _ _ _ hB j.isLt, safeInverseDen_of_regular _ _ hB, hmul,
    Int.mul_tdiv_cancel _ hD, hQ]
  exact ht

end Counting.PrimeChart
