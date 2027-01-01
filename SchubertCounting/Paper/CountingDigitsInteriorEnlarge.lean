module

public import SchubertCounting.Paper.CountingDigitsInteriorBound

/-!
# The interior criterion: the enlargement inside the range

Suppose the interior condition `π^{l-1}𝒪^s ⊆ V, R ⊆ π^{1-l}𝒪^s` holds and reduce the integral
incidences in bases of `V, R`. If the dimension of a subspace in the reduced variable space exceeds
the dimension of the sum of its images, enlarge `V` by `π⁻¹` on lifts of that subspace and `R` by
`π⁻¹` on lifts of the sum of the images. The inclusions remain valid, the initial columns remain
included and the objective increases. Yet the enlarged lattices lie in `π⁻¹V`, `π⁻¹R`,
respectively, hence still in the specified range, which contradicts optimality in the range.

* `exists_enlarge_win`: the enlarged bases (`G_V T_V`, `G_R T_R`), with the inclusions
  `V ⊆ V' ⊆ π⁻¹V` recorded (`T_V⁻¹` and `π T_V` integral);
* `defect_nonpos_interior`: under the upper half of the interior condition, no subspace has positive
  defect for the reductions `red(G_R⁻¹ F_f G_V)`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- A diagonal of nonnegative powers of `π` is integral. -/
theorem isIntMat_diag_piPow {e : Fin s → ℤ} (he : ∀ i, 0 ≤ e i) :
    IsIntMat (diagonal fun i => (piPow (e i) : Laur D)) := fun i j => by
  by_cases h : i = j
  · subst h; rw [diagonal_apply_eq]; exact isIntL_piPow (he i)
  · rw [diagonal_apply_ne _ h]; exact isIntL_zero

/-- `π^j` is central: `π^j M = M π^j`. -/
theorem piDiag_comm (j : ℤ) (M : Matrix (Fin s) (Fin s) (Laur D)) :
    (diagonal fun _ => (piPow j : Laur D)) * M = M * diagonal fun _ => piPow j :=
  Matrix.ext fun i l => by rw [diagonal_mul, mul_diagonal, piPow_comm]

/-- **The enlarged bases with their inclusions.** For integral `Ã_f` with reductions `Ā_f`, a
subspace `L` and `W = ∑_f Ā_f L`, there are `T_V`, `T_R` of orders `-dim L`, `-dim W` with every
`T_R⁻¹ Ã_f T_V` integral, `T_V⁻¹`, `T_R⁻¹` integral, and `π T_V`, `π T_R` integral. -/
theorem exists_enlarge_win {F : Type*} (A : F → Matrix (Fin s) (Fin s) (Laur D))
    (hA : ∀ f, IsIntMat (A f)) (L : Submodule Dᵐᵒᵖ (Fin s → D)) :
    ∃ TV TVi TR TRi : Matrix (Fin s) (Fin s) (Laur D), IsOrdDet TV (-finrank Dᵐᵒᵖ L) ∧
      IsOrdDet TR (-finrank Dᵐᵒᵖ (imgSum (fun f => redMat (A f)) L)) ∧ TRi * TR = 1 ∧
      TVi * TV = 1 ∧ IsIntMat TVi ∧ IsIntMat TRi ∧
      IsIntMat ((diagonal fun _ => (piPow 1 : Laur D)) * TV) ∧
      IsIntMat ((diagonal fun _ => (piPow 1 : Laur D)) * TR) ∧
      ∀ f, IsIntMat (TRi * A f * TV) := by
  classical
  obtain ⟨T, J, hT, hJ, hTJ, -⟩ := exists_adapted L
  obtain ⟨T', J', hT', hJ', -, hW⟩ := exists_adapted (imgSum (fun f => redMat (A f)) L)
  obtain ⟨Ti, h1, h2⟩ : ∃ Ti, T * Ti = 1 ∧ Ti * T = 1 :=
    ⟨((hT.unit⁻¹ : (Matrix (Fin s) (Fin s) D)ˣ) : Matrix (Fin s) (Fin s) D), hT.mul_val_inv,
      hT.val_inv_mul⟩
  obtain ⟨Ti', h1', h2'⟩ : ∃ Ti, T' * Ti = 1 ∧ Ti * T' = 1 :=
    ⟨((hT'.unit⁻¹ : (Matrix (Fin s) (Fin s) D)ˣ) : Matrix (Fin s) (Fin s) D), hT'.mul_val_inv,
      hT'.val_inv_mul⟩
  have hinv : ∀ (U Ui : Matrix (Fin s) (Fin s) D) (J : Finset (Fin s)), Ui * U = 1 →
      dropDiag J 1 * rankLiftMat Ui * (rankLiftMat U * dropDiag J (-1)) = 1 := by
    intro U Ui J hU
    have hl : rankLiftMat Ui * rankLiftMat U = (1 : Matrix (Fin s) (Fin s) (Laur D)) := by
      rw [rankLiftMat, rankLiftMat, ← Matrix.map_mul, hU,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rankLiftMat Ui), hl, Matrix.one_mul, dropDiag_mul]
  have hdrop1 : ∀ J : Finset (Fin s), IsIntMat (dropDiag (D := D) J 1) := fun J =>
    isIntMat_diag_piPow fun i => by split_ifs <;> norm_num
  have hpi : ∀ (U : Matrix (Fin s) (Fin s) D) (J : Finset (Fin s)),
      IsIntMat ((diagonal fun _ => (piPow 1 : Laur D)) * (rankLiftMat U * dropDiag J (-1))) := by
    intro U J
    rw [← Matrix.mul_assoc, piDiag_comm, Matrix.mul_assoc, dropDiag, diag_piPow_mul]
    exact isIntMat_mul (isIntMat_liftMat U) (isIntMat_diag_piPow fun i => by split_ifs <;> norm_num)
  refine ⟨rankLiftMat T * dropDiag J (-1), dropDiag J 1 * rankLiftMat Ti,
    rankLiftMat T' * dropDiag J' (-1), dropDiag J' 1 * rankLiftMat Ti', ?_, ?_,
    hinv T' Ti' J' h2', hinv T Ti J h2, isIntMat_mul (hdrop1 J) (isIntMat_liftMat _),
    isIntMat_mul (hdrop1 J') (isIntMat_liftMat _), hpi T J, hpi T' J', fun f => ?_⟩
  · have := (isIntUnit_liftMat h1 h2).isOrdDet.mul (isOrdDet_dropDiag J)
    rwa [zero_add, hJ] at this
  · have := (isIntUnit_liftMat h1' h2').isOrdDet.mul (isOrdDet_dropDiag J')
    rwa [zero_add, hJ'] at this
  · let N := rankLiftMat Ti' * A f * rankLiftMat T
    have hN : IsIntMat N := isIntMat_mul (isIntMat_mul (isIntMat_liftMat _) (hA f))
      (isIntMat_liftMat _)
    have hred : redMat N = Ti' * redMat (A f) * T := by
      rw [redMat_mul (isIntMat_mul (isIntMat_liftMat _) (hA f)) (isIntMat_liftMat _),
        redMat_mul (isIntMat_liftMat _) (hA f), redMat_liftMat, redMat_liftMat]
    have e : dropDiag J' 1 * rankLiftMat Ti' * A f * (rankLiftMat T * dropDiag J (-1)) =
        dropDiag J' 1 * N * dropDiag J (-1) := by
      simp only [N, Matrix.mul_assoc]
    rw [e]
    intro i l
    rw [dropDiag, dropDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hl : l ∈ J
    · rw [ite_eq_left hl]
      by_cases hi : i ∈ J'
      · rw [ite_eq_left hi, mul_assoc, piPow_comm 1, mul_assoc, piPow_mul]
        simpa [piPow_zero] using hN i l
      · rw [ite_eq_right hi, piPow_zero, one_mul]
        refine isIntL_mul_piPow_neg_one (hN i l) ?_
        have hmem := mulVec_mem_imgSum (fun f => redMat (A f)) f (hTJ l hl)
        obtain ⟨u, hu, hue⟩ := hW _ hmem
        have : redL (N i l) = (Ti' *ᵥ (redMat (A f) *ᵥ fun i => T i l)) i := by
          change redMat N i l = _
          rw [hred, Matrix.mulVec_mulVec]
          rfl
        rw [this, hue, Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
        exact hu i hi
    · rw [ite_eq_right hl, piPow_zero, mul_one]
      split_ifs
      · exact isIntL_mul (isIntL_piPow (by norm_num)) (hN i l)
      · rw [piPow_zero, one_mul]
        exact hN i l

/-- If `π x ∈ π^j 𝒪^s` then `x ∈ π^{j-1} 𝒪^s`. -/
theorem mem_piLat_of_pi {j : ℤ} {x : Fin s → Laur D}
    (h : (diagonal fun _ => (piPow 1 : Laur D)) *ᵥ x ∈ piLat s j) : x ∈ piLat s (j - 1) := by
  rw [mem_piLat_iff_int] at h ⊢
  intro i
  have := h i
  rw [mulVec_diagonal, ← mul_assoc, piPow_mul] at this
  rwa [show -j + 1 = -(j - 1) by ring] at this

/-- **The enlargement inside the range (proof of the interior criterion).** Let `(V, R)` be a
feasible pair with `Σ₁𝒪^s ⊆ R`, optimal among the pairs in the range `π^l𝒪^s ⊆ · ⊆ π^{-l}𝒪^s`
containing the initial columns, with `V, R ⊆ π^{1-l}𝒪^s` (upper half of the interior condition).
Then no subspace has positive defect for the reductions `red(G_R⁻¹ F_f G_V)`. -/
theorem defect_nonpos_interior {ι : Type*} {A : ι → Matrix (Fin s) (Fin s) (Laur D)}
    {S : Matrix (Fin s) (Fin s) (Laur D)} {l : ℕ} {V R : Set (Fin s → Laur D)} {vV vR : ℤ}
    (hVR : IsFeasPair A V R) (hVv : HasVol V vV) (hRv : HasVol R vR) (hwV : IsWin l V)
    (hwR : IsWin l R) (hSR : latOf S ⊆ R) (hV1 : V ⊆ piLat s (1 - l)) (hR1 : R ⊆ piLat s (1 - l))
    (hopt : ∀ (V₁ R₁ : Set (Fin s → Laur D)) (vV₁ vR₁ : ℤ), IsFeasPair A V₁ R₁ → IsWin l V₁ →
      IsWin l R₁ → latOf S ⊆ R₁ → HasVol V₁ vV₁ → HasVol R₁ vR₁ → vR₁ - vV₁ ≤ vR - vV)
    {GV GR GRi : Matrix (Fin s) (Fin s) (Laur D)} (hV : latOf GV = V) (hR : latOf GR = R)
    (hRi : GRi * GR = 1) (L : Submodule Dᵐᵒᵖ (Fin s → D)) :
    defect (fun f => redMat (GRi * A f * GV)) L ≤ 0 := by
  obtain ⟨TV, TVi, TR, TRi, hTV, hTR, hTRi, hTVi, hTVii, hTRii, hpV, hpR, hint⟩ :=
    exists_enlarge_win _ (fun f => isIntMat_conj_feas hVR hV hR hRi f) L
  have hGV := (hVv.isOrdDet_of_latOf hV).mul hTV
  have hGR := (hRv.isOrdDet_of_latOf hR).mul hTR
  have hRi' : GR * GRi = 1 := mul_eq_one_comm_of_divisionRing hRi
  have hTR' : TR * TRi = 1 := mul_eq_one_comm_of_divisionRing hTRi
  -- `latOf G ⊆ latOf (G T) ⊆ π⁻¹ latOf G`
  have hsub : ∀ (G T Ti : Matrix (Fin s) (Fin s) (Laur D)), Ti * T = 1 → IsIntMat Ti →
      latOf G ⊆ latOf (G * T) := by
    rintro G T Ti h hTi _ ⟨v, hv, rfl⟩
    refine ⟨Ti *ᵥ v, isIntL_mulVec hTi hv, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_eq_one_comm_of_divisionRing h,
      Matrix.mul_one]
  have hsup : ∀ (G T : Matrix (Fin s) (Fin s) (Laur D)) (U : Set (Fin s → Laur D)),
      latOf G = U → U ⊆ piLat s (1 - l) →
      IsIntMat ((diagonal fun _ => (piPow 1 : Laur D)) * T) → latOf (G * T) ⊆ piLat s (-l) := by
    rintro G T U hG hU hT _ ⟨v, hv, rfl⟩
    have hmem : (diagonal fun _ => (piPow 1 : Laur D)) *ᵥ ((G * T) *ᵥ v) ∈ piLat s (1 - l) := by
      refine hU (hG ▸ ⟨((diagonal fun _ => (piPow 1 : Laur D)) * T) *ᵥ v,
        isIntL_mulVec hT hv, ?_⟩)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, piDiag_comm,
        Matrix.mul_assoc]
    simpa using mem_piLat_of_pi hmem
  have hfeas : IsFeasPair A (latOf (GV * TV)) (latOf (GR * TR)) := by
    refine ⟨⟨_, hGV.isUnit, rfl⟩, ⟨_, hGR.isUnit, rfl⟩, ?_⟩
    rintro f _ ⟨v, hv, rfl⟩
    refine ⟨(TRi * (GRi * A f * GV) * TV) *ᵥ v, isIntL_mulVec (hint f) hv, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc GR TR TRi, hTR', Matrix.mul_one, hRi', Matrix.one_mul]
  have hVs := hsub GV TV TVi hTVi hTVii
  have hRs := hsub GR TR TRi hTRi hTRii
  rw [hV] at hVs
  rw [hR] at hRs
  have := hopt _ _ _ _ hfeas ⟨hwV.1.trans hVs, hsup GV TV V hV hV1 hpV⟩
    ⟨hwR.1.trans hRs, hsup GR TR R hR hR1 hpR⟩ (hSR.trans hRs)
    ⟨_, hGV.isUnit, rfl, hGV⟩ ⟨_, hGR.isUnit, rfl, hGR⟩
  unfold defect
  linarith

end Counting
