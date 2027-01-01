module

public import SchubertCounting.Paper.CountingFixedJoinCompression
public import SchubertCounting.Paper.CountingJoinCongruenceOrder
public import SchubertCounting.Paper.CountingRankOptExist

/-! # Zero outputs and output profiles under fixed substitutions -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

section Scale

variable {D : Type} [DivisionRing D]

private theorem piScale_mul {m n p : Type*} [Fintype n] (b : ℤ)
    (A : Matrix m n (Laur D)) (B : Matrix n p (Laur D)) :
    piScale b A * B = piScale b (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private theorem mapL_piScale {S : Type} [DivisionRing S] {m n : Type*}
    (φ : D →+* S) (b : ℤ) (A : Matrix m n (Laur D)) :
    (piScale b A).map (mapL φ) = piScale b (A.map (mapL φ)) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, Matrix.map_apply, map_mul, mapL_piPow]

private theorem rankKronR_piScale {m n : Type*} {h : ℕ} (b : ℤ) (A : Matrix m n (Laur D)) :
    rankKronR (h := h) (piScale b A) = piScale b (rankKronR A) := by
  refine Matrix.ext fun i j => ?_
  simp only [rankKronR, piScale, Matrix.of_apply]
  split_ifs <;> simp

private theorem piScale_lower_bound {m n : Type*} (a : ℤ) (A : Matrix m n (Laur D))
    (h : IsIntMat (piScale (-a) A)) (i : m) (j : n) : (a : WithTop ℤ) ≤ ordL (A i j) := by
  by_cases hz : A i j = 0
  · simp [hz, ordL]
  have hπ : (piPow (-a) : Laur D) ≠ 0 := piPow_ne_zero' _
  have h0 : IsIntL (piPow (-a) * A i j) := h i j
  have h1 := (isIntL_iff_ordZ (mul_ne_zero hπ hz)).mp h0
  rw [(ordZ_mul hπ hz).1, ordZ_piPow] at h1
  rw [ordL_of_ne hz, WithTop.coe_le_coe]
  omega

private theorem redMat_piScale_neg {m n : Type*} (a : ℤ) (A : Matrix m n (Laur D)) :
    redMat (piScale (-a) A) = laurCoeffMat A a := by
  refine Matrix.ext fun i j => ?_
  change coeffL (piPow (-a) * A i j) 0 = coeffL (A i j) a
  rw [coeffL_piPow_mul, zero_sub, neg_neg]

private theorem unitScalar_isUnit (a : D) (ha : a ≠ 0) :
    IsUnit (Matrix.of (fun _ _ => a) : Matrix Unit Unit D) := by
  refine ⟨⟨_, Matrix.of (fun _ _ => a⁻¹), ?_, ?_⟩, rfl⟩
  · refine Matrix.ext fun ⟨⟩ ⟨⟩ => ?_
    simp [Matrix.mul_apply, ha]
  · refine Matrix.ext fun ⟨⟩ ⟨⟩ => ?_
    simp [Matrix.mul_apply, ha]

private theorem scalarOutput_normalize (f : Matrix Unit Unit (Laur D)) (hf : f ≠ 0) :
    IsIntUnit (piScale (-ordZ (f () ())) f) := by
  have h : f () () ≠ 0 := fun hz => hf (Matrix.ext fun ⟨⟩ ⟨⟩ => hz)
  have hInt : IsIntMat (piScale (-ordZ (f () ())) f) :=
    fun ⟨⟩ ⟨⟩ => isIntL_piPow_neg_ordZ (f () ())
  apply isIntUnit_of_isUnit_redMat hInt
  rw [redMat_piScale_neg]
  have he : laurCoeffMat f (ordZ (f () ())) =
      (Matrix.of (fun _ _ => coeffL (f () ()) (ordZ (f () ()))) : Matrix Unit Unit D) :=
    Matrix.ext fun ⟨⟩ ⟨⟩ => rfl
  rw [he]
  exact unitScalar_isUnit _ (coeffL_ordZ h)

end Scale

section Profile

variable {E S ι : Type} [DivisionRing E] [DivisionRing S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {h s bound : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- If a generic output vanishes, its fixed-tuple output vanishes. The proof transfers
integrality after arbitrary central Laurent shifts. -/
theorem zero_fixedTuple_output (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY0 : Y none = 1)
    (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (hFull : PreservesFullness φ Y bound) (hs : s ≤ bound)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (U : Matrix Unit (Fin s) (Laur E)) (V : Matrix (Fin s) Unit (Laur E))
    (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (hJ : J.val = letterPencilLaur C)
    (A : (Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S))ˣ)
    (hA : A.val = letterTensorLaur φ C Y)
    (hJOut : U.map inc * (J⁻¹).val * V.map inc = 0) :
    (rankKronR (h := h) (U.map (mapL φ)) * (A⁻¹).val * rankKronR (h := h) (V.map (mapL φ)) :
      Matrix (Unit × Fin h) (Unit × Fin h) (Laur S)) = 0 := by
  obtain ⟨P, Q, B, hP, hQ, hC, hRed, hB, hJB, -⟩ :=
    letterPencilLaur_normalize_with_output C U V J hJ
  have hEval := hFull hs (fun i => redMat (P * C i * Q)) hRed
  have h0 : IsUnit (Y none) := hY0.symm ▸ isUnit_one
  refine Matrix.ext fun i j => laur_ext fun a => ?_
  let b := -a - 1
  let U' := piScale b U
  have hGen : IsIntMat (U'.map inc * (J⁻¹).val * V.map inc) := by
    unfold U'
    rw [mapL_piScale, piScale_mul, piScale_mul, hJOut]
    exact fun i j => by simpa [piScale] using (isIntL_zero : IsIntL (0 : Laur G))
  have hGen' := letterPencilLaur_output_change C U' V J hJ hP hQ hJB
  have hT := isIntMat_tensOutput_of_normalized φ C U' V P Q hP hQ hC
    Y hY h0 hEval A hA hB hJB (hGen' ▸ hGen)
  unfold U' at hT
  rw [mapL_piScale, rankKronR_piScale, piScale_mul, piScale_mul] at hT
  have hz := hT i j (-1) (by omega)
  have hb : (-1 : ℤ) - b = a := by
    dsimp [b]
    omega
  rw [Matrix.zero_apply, coeffL_zero]
  simpa only [piScale, Matrix.of_apply, coeffL_piPow_mul, hb] using hz

/-- The scalar output order and invertibility of the initial coefficient are preserved
at the fixed tuple. -/
theorem fixedTuple_output_profile (φ : E →+* S)
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY0 : Y none = 1)
    (hY : ∀ i a b c, Commute (Y i a b) (φ c))
    (hFull : PreservesFullness φ Y bound) (hs : s + 1 ≤ bound)
    (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (U : Matrix Unit (Fin s) (Laur E)) (V : Matrix (Fin s) Unit (Laur E))
    (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (hJ : J.val = letterPencilLaur C)
    (A : (Matrix (Fin s × Fin h) (Fin s × Fin h) (Laur S))ˣ)
    (hA : A.val = letterTensorLaur φ C Y) :
    let f := U.map inc * (J⁻¹).val * V.map inc
    let out := rankKronR (U.map (mapL φ)) * (A⁻¹).val * rankKronR (V.map (mapL φ))
    (f = 0 ∧ out = 0) ∨
      f ≠ 0 ∧ IsUnit (laurCoeffMat out (ordZ (f () ()))) ∧
        ∀ i j, (ordZ (f () ()) : WithTop ℤ) ≤ ordL (out i j) := by
  let f := U.map inc * (J⁻¹).val * V.map inc
  let out := rankKronR (h := h) (U.map (mapL φ)) * (A⁻¹).val * rankKronR (V.map (mapL φ))
  by_cases hf : f = 0
  · exact Or.inl ⟨hf, zero_fixedTuple_output φ Y hY0 hY hFull (by omega) C U V J hJ A hA hf⟩
  · let d := ordZ (f () ())
    let U' := piScale (-d) U
    have hJ' : IsIntUnit (U'.map inc * (J⁻¹).val * V.map inc) := by
      unfold U'
      rw [mapL_piScale, piScale_mul, piScale_mul]
      exact scalarOutput_normalize f hf
    have ht := isIntUnit_fixedTuple_output φ Y hY0 hY hFull hs C U' V J hJ A hA hJ'
    unfold U' at ht
    rw [mapL_piScale, rankKronR_piScale, piScale_mul, piScale_mul] at ht
    have ht' : IsIntUnit (piScale (-d) out) := ht
    have hRed := ht'.isUnit_redMat
    rw [redMat_piScale_neg] at hRed
    exact Or.inr ⟨hf, hRed, piScale_lower_bound d out ht'.1⟩

end Profile

end Counting.FixedJoin
