module

public import SchubertCounting.Paper.CountingCoeffCompressSpecialize

/-!
# Specializing coefficients with arbitrary Laurent ends

Two finite Laurent endpoint maps can be shifted into the valuation ring without changing
the coefficient identity. The finite truncation for the resulting identity can be longer
than the input representation. It is only a witness for the comparison at a full point.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E S ι m n p : Type*} [DivisionRing E] [DivisionRing S] {h : ℕ}

private noncomputable def shiftLaurMat (d : ℤ) (A : Matrix m n (Laur E)) : Matrix m n (Laur E) :=
  A.map (piPow d * ·)

private theorem exists_integral_shift [Fintype m] [Fintype n] (A : Matrix m n (Laur E)) :
    ∃ d : ℕ, IsIntMat (shiftLaurMat d A) := by
  let f (a : m × n) : ℕ := (-ordZ (A a.1 a.2)).toNat
  let d : ℕ := Finset.univ.sup f
  refine ⟨d, fun i k a ha => ?_⟩
  change coeffL (piPow d * A i k) a = 0
  have h : f (i, k) ≤ d := Finset.le_sup (Finset.mem_univ (i, k))
  have hf : -ordZ (A i k) ≤ (f (i, k) : ℤ) := by dsimp [f]; omega
  have h' : -ordZ (A i k) ≤ (d : ℤ) := hf.trans (Int.ofNat_le.mpr h)
  rw [coeffL_piPow_mul]
  exact coeffL_lt_ordZ (by omega)

private theorem shiftLaurMat_map (φ : E →+* S) (d : ℤ) (A : Matrix m n (Laur E)) :
    (shiftLaurMat d A).map (mapL φ) = shiftLaurMat d (A.map (mapL φ)) := by
  refine Matrix.ext fun i j => ?_
  simp [shiftLaurMat, mapL_piPow]

private theorem shiftLaurMat_Kron (d : ℤ) (A : Matrix m n (Laur E)) :
    rankKronR (h := h) (shiftLaurMat d A) = shiftLaurMat d (rankKronR A) := by
  refine Matrix.ext fun ⟨r, a⟩ ⟨c, b⟩ => ?_
  by_cases hab : a = b <;> simp [rankKronR, shiftLaurMat, hab]

private theorem shiftLaurMat_mul [Fintype n] (d : ℤ) (A : Matrix m n (Laur E))
    (B : Matrix n p (Laur E)) : shiftLaurMat d A * B = shiftLaurMat d (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [shiftLaurMat, Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, mul_assoc]

private theorem mul_shiftLaurMat [Fintype n] (d : ℤ) (A : Matrix m n (Laur E))
    (B : Matrix n p (Laur E)) : A * shiftLaurMat d B = shiftLaurMat d (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [shiftLaurMat, Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_assoc, ← piPow_comm, mul_assoc]

private theorem shiftLaurMat_shiftLaurMat (a b : ℤ) (A : Matrix m n (Laur E)) :
    shiftLaurMat a (shiftLaurMat b A) = shiftLaurMat (a + b) A := by
  refine Matrix.ext fun i j => ?_
  simp [shiftLaurMat, ← mul_assoc, piPow_mul]

private theorem laurCoeffMat_shiftLaurMat (a j : ℤ) (A : Matrix m n (Laur E)) :
    laurCoeffMat (shiftLaurMat a A) j = laurCoeffMat A (j - a) := by
  refine Matrix.ext fun i k => ?_
  simp [laurCoeffMat, shiftLaurMat, coeffL_piPow_mul]

private theorem shiftLaurMat_output_coeff [Fintype m] (a b j : ℤ)
    (U : Matrix p m (Laur E)) (B : Matrix m m (Laur E)) (V : Matrix m p (Laur E)) :
    laurCoeffMat (shiftLaurMat a U * B * shiftLaurMat b V) (j + (b + a)) =
      laurCoeffMat (U * B * V) j := by
  rw [shiftLaurMat_mul, mul_shiftLaurMat, shiftLaurMat_mul, shiftLaurMat_shiftLaurMat,
    laurCoeffMat_shiftLaurMat, add_sub_cancel_right]

private theorem laurCoeffMat_eq_zero_of_neg {A : Matrix m n (Laur E)} (hA : IsIntMat A) {j : ℤ}
    (hj : j < 0) : laurCoeffMat A j = 0 :=
  Matrix.ext fun i k => hA i k j hj

private theorem isIntMat_mapL_rect (φ : E →+* S) {A : Matrix m n (Laur E)} (hA : IsIntMat A) :
    IsIntMat (A.map (mapL φ)) :=
  fun i k => isIntL_mapL (hA i k)

private theorem isIntMat_rankKronR {A : Matrix m n (Laur E)} (hA : IsIntMat A) :
    IsIntMat (rankKronR (h := h) A) := by
  intro x y
  unfold rankKronR
  split_ifs
  · exact hA _ _
  · exact isIntL_zero

variable [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

local notation "FreeSeries" => MNSeries (CostGroup ι 0) E

/-- A Laurent coefficient is preserved under full substitutions even when the
end maps of the normalized Laurent pencil are not integral. -/
theorem laurCoeffMat_eq_at_tensor_of_shift (ψ : E →+* S)
    (C : Option ι → Matrix m m (Laur E)) (C' : Option ι → Matrix n n E)
    (U : Matrix p m (Laur E)) (V : Matrix m p (Laur E)) (U' : Matrix p n E)
    (V' : Matrix n p E) (hC : ∀ f, IsIntMat (C f))
    (Y : Option ι → Matrix (Fin h) (Fin h) S) (hY : ∀ f a b c, Commute (Y f a b) (ψ c))
    (h0 : IsUnit (Y none)) (j : ℤ)
    {B : Matrix m m (Laur FreeSeries)} {B' : Matrix n n FreeSeries}
    (hB : IsIntMat B) (hAB : letterPencilLaur C * B = 1)
    (hAB' : evalDivisionPencil MNSeries.C C' magnusLetter * B' = 1)
    (hD : laurCoeffMat (U.map (mapL MNSeries.C) * B * V.map (mapL MNSeries.C)) j =
      U'.map MNSeries.C * B' * V'.map MNSeries.C)
    {T : Matrix (m × Fin h) (m × Fin h) (Laur S)} {T' : Matrix (n × Fin h) (n × Fin h) S}
    (hT : IsIntMat T) (hQT : letterTensorLaur ψ C Y * T = 1)
    (hQT' : divisionPencilTensor ψ C' Y * T' = 1) :
    laurCoeffMat (rankKronR (U.map (mapL ψ)) * T * rankKronR (V.map (mapL ψ))) j =
      tensorBorderBlock ψ U' (1 : Matrix (Fin h) (Fin h) S) * T' * tensorBorderBlock ψ V' 1 := by
  obtain ⟨a, ha⟩ := exists_integral_shift U
  obtain ⟨b, hb⟩ := exists_integral_shift V
  let degree := j + ((b : ℤ) + a)
  have hg :
      laurCoeffMat ((shiftLaurMat a U).map (mapL MNSeries.C) * B *
        (shiftLaurMat b V).map (mapL MNSeries.C)) degree =
          laurCoeffMat (U.map (mapL MNSeries.C) * B * V.map (mapL MNSeries.C)) j := by
    rw [shiftLaurMat_map, shiftLaurMat_map, shiftLaurMat_output_coeff]
  have ht :
      laurCoeffMat (rankKronR ((shiftLaurMat a U).map (mapL ψ)) * T *
        rankKronR ((shiftLaurMat b V).map (mapL ψ))) degree =
          laurCoeffMat (rankKronR (U.map (mapL ψ)) * T * rankKronR (V.map (mapL ψ))) j := by
    rw [shiftLaurMat_map, shiftLaurMat_map, shiftLaurMat_Kron, shiftLaurMat_Kron,
      shiftLaurMat_output_coeff]
  by_cases hd : 0 ≤ degree
  · let d := degree.toNat
    have hd' : (d : ℤ) = degree := Int.toNat_of_nonneg hd
    have hD' :
        laurCoeffMat ((shiftLaurMat a U).map (mapL MNSeries.C) * B *
          (shiftLaurMat b V).map (mapL MNSeries.C)) d =
            U'.map MNSeries.C * B' * V'.map MNSeries.C := by rw [hd', hg, hD]
    have h := laurCoeffMat_eq_at_tensor ψ C C' U' V' hC ha hb Y hY h0 (Fin.last d)
      hB hAB hAB' hD' hT hQT hQT'
    rw [Fin.val_last, hd', ht] at h
    exact h
  · have hneg : degree < 0 := lt_of_not_ge hd
    have hgu := isIntMat_mapL_rect (MNSeries.C : E →+* FreeSeries) ha
    have hgv := isIntMat_mapL_rect (MNSeries.C : E →+* FreeSeries) hb
    have htu := isIntMat_rankKronR (h := h) (isIntMat_mapL_rect ψ ha)
    have htv := isIntMat_rankKronR (h := h) (isIntMat_mapL_rect ψ hb)
    have hZeroG := laurCoeffMat_eq_zero_of_neg (isIntMat_mul (isIntMat_mul hgu hB) hgv) hneg
    have hZeroT := laurCoeffMat_eq_zero_of_neg (isIntMat_mul (isIntMat_mul htu hT) htv) hneg
    rw [hg, hD] at hZeroG
    rw [← ht, hZeroT]
    let F := LetterCoefficients.costSeries (E := E) (0 : ι → ℤ)
    have hzero : (0 : Matrix p n E).map (MNSeries.C : E →+* FreeSeries) * B' *
        V'.map MNSeries.C = U'.map MNSeries.C * B' * V'.map MNSeries.C := by
      rw [hZeroG]
      simp
    have hEq := affine_outputs_eq_at_tensor F ψ C' C' V' V' 0 U' Y hY h0
      hAB' hAB' hzero hQT' hQT'
    have hz : tensorBorderBlock ψ (0 : Matrix p n E) (1 : Matrix (Fin h) (Fin h) S) = 0 := by
      refine Matrix.ext fun i k => ?_
      simp [tensorBorderBlock]
    simpa only [hz, Matrix.zero_mul] using hEq

/-- An individual nonnegative coefficient of a normalized Laurent output has a finite
affine system. The potentially large truncation in this existence proof depends on the
orders of the two ends. -/
theorem exists_laurCoeffMat_affine (C : Option ι → Matrix m m (Laur E))
    (U : Matrix p m (Laur E)) (V : Matrix m p (Laur E))
    (hC : ∀ f, IsIntMat (C f)) {B : Matrix m m (Laur FreeSeries)}
    (hB : IsIntMat B) (hAB : letterPencilLaur C * B = 1) (j : ℕ) :
    ∃ (d : ℕ) (C' : Option ι → Matrix (m × Fin d) (m × Fin d) E)
      (U' : Matrix p (m × Fin d) E) (V' : Matrix (m × Fin d) p E)
      (B' : Matrix (m × Fin d) (m × Fin d) FreeSeries),
      evalDivisionPencil MNSeries.C C' magnusLetter * B' = 1 ∧
      laurCoeffMat (U.map (mapL MNSeries.C) * B * V.map (mapL MNSeries.C)) j =
        U'.map MNSeries.C * B' * V'.map MNSeries.C := by
  obtain ⟨a, ha⟩ := exists_integral_shift U
  obtain ⟨b, hb⟩ := exists_integral_shift V
  let t := j + (b + a)
  let t' : Fin (t + 1) := Fin.last t
  let hN : 0 < t + 1 := Nat.zero_lt_succ t
  refine ⟨t + 1, fun f => truncMat (t + 1) (C f), truncOutput t' (shiftLaurMat a U),
    truncRhs hN (shiftLaurMat b V), truncMat (t + 1) B, ?_, ?_⟩
  · rw [← truncMat_letterPencilLaur, ← truncMat_mul (isIntMat_letterPencilLaur C hC) hB,
      hAB, truncMat_one]
  · have h := laurCoeffMat_eq_trunc_output_mapL MNSeries.C ha hB hb t'
    have ht : ((t'.val : ℕ) : ℤ) = (j : ℤ) + ((b : ℤ) + a) := by
      change (t : ℤ) = _
      simp [t, Nat.cast_add]
    rw [shiftLaurMat_map, shiftLaurMat_map, ht, shiftLaurMat_output_coeff] at h
    exact h


/-- An integral scalar or matrix output remains integral at every central substitution
keeping the normalized reduction full. -/
theorem isIntMat_laurOutput_at_tensor (ψ : E →+* S)
    (C : Option ι → Matrix m m (Laur E)) (U : Matrix p m (Laur E)) (V : Matrix m p (Laur E))
    (hC : ∀ f, IsIntMat (C f)) (Y : Option ι → Matrix (Fin h) (Fin h) S)
    (hY : ∀ f a b c, Commute (Y f a b) (ψ c)) (h0 : IsUnit (Y none))
    {B : Matrix m m (Laur FreeSeries)} (hB : IsIntMat B) (hAB : letterPencilLaur C * B = 1)
    (hInt : IsIntMat (U.map (mapL MNSeries.C) * B * V.map (mapL MNSeries.C)))
    {T : Matrix (m × Fin h) (m × Fin h) (Laur S)}
    (hT : IsIntMat T) (hQT : letterTensorLaur ψ C Y * T = 1) :
    IsIntMat (rankKronR (U.map (mapL ψ)) * T * rankKronR (V.map (mapL ψ))) := by
  intro i k j hj
  let C' : Option ι → Matrix (Fin 0) (Fin 0) E := fun _ => 0
  have hg : evalDivisionPencil MNSeries.C C' magnusLetter *
      (0 : Matrix (Fin 0) (Fin 0) FreeSeries) = 1 :=
    Matrix.ext fun x _ => Fin.elim0 x
  have ht : divisionPencilTensor ψ C' Y * (0 : Matrix (Fin 0 × Fin h) (Fin 0 × Fin h) S) = 1 :=
    Matrix.ext fun x _ => Fin.elim0 x.1
  have hD : laurCoeffMat (U.map (mapL MNSeries.C) * B * V.map (mapL MNSeries.C)) j =
      (0 : Matrix p (Fin 0) E).map MNSeries.C * (0 : Matrix (Fin 0) (Fin 0) FreeSeries) *
        (0 : Matrix (Fin 0) p E).map MNSeries.C := by
    rw [Matrix.mul_zero, Matrix.zero_mul]
    exact laurCoeffMat_eq_zero_of_neg hInt hj
  have hOut := laurCoeffMat_eq_at_tensor_of_shift ψ C C' U V 0 0 hC Y hY h0 j
    hB hAB hg hD hT hQT ht
  rw [Matrix.mul_zero, Matrix.zero_mul] at hOut
  exact congrFun (congrFun hOut i) k


end Counting
