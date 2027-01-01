module

public import SchubertCounting.Paper.CountingFullDifferentialLogOmission
public import SchubertCounting.Paper.CountingFullDifferentialLogTriangle
public import SchubertCounting.Paper.CountingFullDifferentialTraceTensor
public import SchubertCounting.Paper.CountingFullDifferentialDiagonalChange
public import SchubertCounting.Paper.CountingTriangleLatticeRepresentatives

/-! # The integral logarithmic tensor in the three flag charts -/

@[expose] public section

namespace Counting

open Matrix FullDifferential
open scoped TensorProduct

variable {m : ℕ} {k K Γ V W : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module K W] [Module k W]

/-- The triangle expression of the logarithmic tensor has determinant one in the
ordered first-factor list from the three flag charts. The diagonal can be
changed to the opposite diagonal by a permutation and an integral omission shift. -/
theorem ThreeFlagSpanData.exists_flag_log_tensor_diagonal_shift
    {ν : AddValuation K (WithTop Γ)} {ψ : Γ →+ V} {u v w : Equiv.Perm (Fin (m + 1))}
    {g F G b : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (data : ThreeFlagSpanData ν ψ u v w g F G) (D : Derivation k K W)
    (hb : InUpperBorel b) (he : g * G = F * b) (hgl : ∀ i j, i < j → g i j = 0)
    (hgd : ∀ i, g i i ≠ 0) :
    let δ := matrixDiagonalLogPivots D data.target.target
    let x := chartOmissionLogs D data.firstPath.steps data.firstPath.coeff
    let y := chartOmissionLogs D data.secondPath.steps data.secondPath.coeff
    let z := chartOmissionLogs D data.thirdPath.steps data.thirdPath.coeff
    let p := y ++ List.ofFn δ ++ x.reverse ++ z
    ∃ C : Matrix (Fin p.length) (Fin p.length) ℤ, C.det = 1 ∧
      matrixLogExchangeTensor D data.target.target + logPivotPairing δ δ =
        logTensorMatrix (R := K) p.get C ∧
      ∃ ρ : Equiv.Perm (Fin (m + 1)), ∀ i,
        δ i - matrixDiagonalLogPivots D data.target.diagonal (ρ i) ∈
          chartIntegralSpan (x ++ y ++ z) := by
  intro δ x y z p
  obtain ⟨X₀, C_F, C_G, C_H, hX, hCF, hCG, hCH, hF, hG, hH⟩ :=
    data.exists_normalized_triangle hb he
  let A := data.target
  let B := A.diagonal * A.right
  let σ := Fin.revPerm * v
  let R := permMatrixUnit K (m + 1) Fin.revPerm * B
  let X := X₀ * permMatrixUnit K (m + 1) σ
  have htF : (A.target * X).val = data.firstPath.repr * C_F.val := hF
  have htG : X.val = data.secondPath.repr * C_G.val := hG
  have htH : (R * X).val = data.thirdPath.repr * C_H.val := hH
  obtain ⟨ηF, trF, hTF⟩ := data.firstPath.exists_log_omission_tensor_of_repr D hCF htF
  obtain ⟨ηG, trG, hTG⟩ := data.secondPath.exists_log_omission_tensor_of_repr D hCG htG
  obtain ⟨ηH, trH, hTH⟩ := data.thirdPath.exists_log_omission_tensor_of_repr D hCH htH
  have hfactor : A.target = A.left * R := by
    rw [A.matrix_eq]
    simp only [R, B, mul_assoc]
  have hB : InUpperBorel B.val := A.diagUnit.inUpperBorel.mul A.rightUni.inUpperBorel
  have hgL (i j) (hij : i < j) : A.target.val i j = 0 := by
    rw [A.target_eq]
    exact hgl i j hij
  have hgD (i) : A.target.val i i ≠ 0 := by
    rw [A.target_eq]
    exact hgd i
  obtain ⟨h0, hδ, hs, ho⟩ := matrixTriangle_logPivot_endpoints
    D hfactor A.leftUni hB hX hgL hgD σ
  rw [h0] at trG
  rw [hs] at trF
  rw [ho] at trH
  obtain ⟨C, hCu, hCd, hC⟩ :=
      (triangle_logTriangularTensor (R := K) trG trF trH hδ).exists_coefficientMatrix
  have hT := matrixLogExchangeTensor_triangle D hfactor A.leftUni hB hX hgL hgD (insertionWord σ)
  dsimp only at hT
  rw [wordPerm_insertionWord] at hT
  change matrixLogExchangeTensor D A.target + logPivotPairing δ δ =
    matrixLogExchangeTensor D (A.target * X) - matrixLogExchangeTensor D X -
      matrixLogExchangeTensor D (R * X) + logPivotPairing δ (matrixLogPivots D (A.target * X)) at hT
  rw [hTF, hTG, hTH] at hT
  change matrixLogExchangeTensor D A.target + logPivotPairing δ δ =
    -pairedLogTensor x ηF - -pairedLogTensor y ηG - -pairedLogTensor z ηH +
      logPivotPairing δ (matrixLogPivots D (A.target * X)) at hT
  refine ⟨C, ?_, ?_, ?_⟩
  · rw [Matrix.det_of_isUpperTriangular hCu]
    simp only [hCd, Finset.prod_const_one]
  · rw [hT, ← hC]
    abel
  · obtain ⟨ρ, hρ⟩ := triangle_diagonal_perm_shift trG trF trH hδ
    have hdiag (i) : matrixDiagonalLogPivots D B i =
        matrixDiagonalLogPivots D A.diagonal i := by
      simp only [B, matrixDiagonalLogPivots, Units.val_mul,
        IsUpper.mul_apply_self A.diagUnit.inUpperBorel.1 A.rightUni.1, A.rightUni.2, mul_one]
    refine ⟨Fin.revPerm * ρ, fun i => ?_⟩
    change δ i - matrixDiagonalLogPivots D A.diagonal ((ρ i).rev) ∈ chartIntegralSpan (x ++ y ++ z)
    have hh := hρ i
    change δ i - matrixDiagonalLogPivots D B ((ρ i).rev) ∈ chartIntegralSpan (x ++ y ++ z) at hh
    rwa [hdiag] at hh

end Counting
