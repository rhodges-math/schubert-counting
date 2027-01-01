module

public import SchubertCounting.Paper.CountingRankOptAdapt

/-!
# The enlargement argument of the optimum formula

Fix a maximizing pair and let `Ā_f` be the reduction of `G_R⁻¹ A_f G_V`. Suppose some right
subspace `L ⊆ 𝔻^s` satisfied `dim L > dim W` for `W = ∑_f Ā_f L`. Enlarge `V` by adjoining `π⁻¹`
times lifts of a basis of `L` in `V`, and enlarge `R` in the same way using `W`. For a lift `v`
of a vector in `L`, the image `A_f v` differs from a lift of an element of `W` by a vector of
`π R`. Thus all inclusions persist. This increases the difference by `dim L - dim W`, a
contradiction.

* `exists_enlarge`: the enlarged bases, in the coordinates of the given ones;
* `OptData.defect_nonpos`: **for a maximizing pair no subspace has positive defect** for the
  reductions `Ā_f`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- **The enlarged bases.** For integral `Ã_f` with reductions `Ā_f`, a subspace `L` and
`W = ∑_f Ā_f L`, there are `T_V`, `T_R` of orders `-dim L`, `-dim W` with every
`T_R⁻¹ Ã_f T_V` integral. -/
theorem exists_enlarge {F : Type*} (A : F → Matrix (Fin s) (Fin s) (Laur D))
    (hA : ∀ f, IsIntMat (A f)) (L : Submodule Dᵐᵒᵖ (Fin s → D)) :
    ∃ TV TR TRi : Matrix (Fin s) (Fin s) (Laur D), IsOrdDet TV (-finrank Dᵐᵒᵖ L) ∧
      IsOrdDet TR (-finrank Dᵐᵒᵖ (imgSum (fun f => redMat (A f)) L)) ∧ TRi * TR = 1 ∧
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
  refine ⟨rankLiftMat T * dropDiag J (-1), rankLiftMat T' * dropDiag J' (-1),
    dropDiag J' 1 * rankLiftMat Ti', ?_, ?_, ?_, fun f => ?_⟩
  · have := (isIntUnit_liftMat h1 h2).isOrdDet.mul (isOrdDet_dropDiag J)
    rwa [zero_add, hJ] at this
  · have := (isIntUnit_liftMat h1' h2').isOrdDet.mul (isOrdDet_dropDiag J')
    rwa [zero_add, hJ'] at this
  · have hl : rankLiftMat Ti' * rankLiftMat T' = (1 : Matrix (Fin s) (Fin s) (Laur D)) := by
      rw [rankLiftMat, rankLiftMat, ← Matrix.map_mul, h2',
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rankLiftMat Ti'), hl, Matrix.one_mul, dropDiag_mul]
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

namespace OptData

variable {k : Type} [Field k] {r : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)

omit [Fintype F] in
/-- **For a maximizing pair no subspace has positive defect** for the reductions
`Ā_f = red(G_R⁻¹ A_f G_V)` (proof of the optimum formula). -/
theorem defect_nonpos {d : ℤ} (hmax : P.IsMaxValue d) {V R : Set (Fin s → Laur (SkewD k r))}
    (hd : P.IsMaximizing d V R) {GV GR GRi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))}
    (hV : latOf GV = V) (hR : latOf GR = R) (hRi : GRi * GR = 1)
    (L : Submodule (SkewD k r)ᵐᵒᵖ (Fin s → SkewD k r)) :
    defect (fun f => redMat (GRi * P.rawMat k f * GV)) L ≤ 0 := by
  obtain ⟨hf, vV, vR, hVv, hRv, rfl⟩ := hd
  obtain ⟨TV, TR, TRi, hTV, hTR, hTRi, hint⟩ := exists_enlarge _
    (fun f => isIntMat_conj_of_feasible P hf hV hR hRi f) L
  have hGV := (hVv.isOrdDet_of_latOf hV).mul hTV
  have hGR := (hRv.isOrdDet_of_latOf hR).mul hTR
  have hRi' : GR * GRi = 1 := mul_eq_one_comm_of_divisionRing hRi
  have hTR' : TR * TRi = 1 := mul_eq_one_comm_of_divisionRing hTRi
  have hfeas : P.IsFeasible (latOf (GV * TV)) (latOf (GR * TR)) := by
    refine ⟨⟨_, hGV.isUnit, rfl⟩, ⟨_, hGR.isUnit, rfl⟩, ?_⟩
    rintro f _ ⟨v, hv, rfl⟩
    refine ⟨(TRi * (GRi * P.rawMat k f * GV) * TV) *ᵥ v, isIntL_mulVec (hint f) hv, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc GR TR TRi, hTR', Matrix.mul_one, hRi', Matrix.one_mul]
  have := hmax.1 _ _ _ _ hfeas ⟨_, hGV.isUnit, rfl, hGV⟩ ⟨_, hGR.isUnit, rfl, hGR⟩
  unfold defect
  linarith

end OptData

end Counting
