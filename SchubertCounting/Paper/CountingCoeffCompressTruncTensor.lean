module

public import SchubertCounting.Paper.CountingCoeffCompressTruncEnds
public import SchubertCounting.Paper.CountingCoeffPathTensor

/-!
# Fullness of coefficient truncation at a full reduction point

At a full point of the reduced pencil the specialized Laurent inverse is integral.
Truncation commutes with tensor evaluation, after exchanging the two copy indices.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k E ι : Type*} [Field k] [DivisionRing E] [Algebra k E]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {s h : ℕ}

local notation "S" => MNSeries (CostGroup ι 0) E
local notation "coeffC" => (MNSeries.C : E →+* S)

omit [LinearOrder ι] [WellFoundedLT ι] in
private theorem letterTensorLaur_eq_tensMat (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (H : Option ι → Matrix (Fin h) (Fin h) k) :
    letterTensorLaur (RingHom.id E) C (fun f => (H f).map (algebraMap k E)) = tensMat C H := by
  exact letterTensorLaur_eq_tensMat_reindex C H (Equiv.refl _)

/-- The coefficient truncation stays full at every full point of the normalized
reduction. The generic inverse and exact scalar output are the truncated ones. -/
theorem exists_truncated_affine_at_tensor (C : Option ι → Matrix (Fin s) (Fin s) (Laur E))
    (U : Matrix Unit (Fin s) (Laur E)) (V : Matrix (Fin s) Unit (Laur E))
    (H : Option ι → Matrix (Fin h) (Fin h) k) (hC : ∀ f, IsIntMat (C f))
    (hU : IsIntMat U) (hV : IsIntMat V) (hRed : IsUnit (tensMat (fun f => redMat (C f)) H))
    (B : Matrix (Fin s) (Fin s) (Laur S)) (hB : IsIntMat B) (hAB : letterPencilLaur C * B = 1)
    (j : ℕ) :
    let n := s * (j + 1)
    ∃ (C' : Option ι → Matrix (Fin n) (Fin n) E) (u' v' : Fin n → E)
      (B' : Matrix (Fin n) (Fin n) S)
      (A' : (Matrix (Fin n × Fin h) (Fin n × Fin h) E)ˣ),
      (↑A' : Matrix (Fin n × Fin h) (Fin n × Fin h) E) = tensMat C' H ∧
      evalDivisionPencil coeffC C' magnusLetter * B' = 1 ∧
      laurCoeffMat (U.map (mapL coeffC) * B * V.map (mapL coeffC)) j =
        (replicateRow Unit u').map coeffC * B' * (replicateCol Unit v').map coeffC := by
  let n := s * (j + 1)
  let e : Fin n ≃ Fin s × Fin (j + 1) := finProdFinEquiv.symm
  let C₀ := fun f => truncMat (j + 1) (C f)
  let U₀ := truncOutput (Fin.last j) U
  let V₀ := truncRhs (Nat.zero_lt_succ j) V
  let C' := fun f => (C₀ f).submatrix e e
  let U' := U₀.submatrix id e
  let V' := V₀.submatrix e id
  let B₀ := truncMat (j + 1) B
  let B' := B₀.submatrix e e
  let Y : Option ι → Matrix (Fin h) (Fin h) E := fun f => (H f).map (algebraMap k E)
  let T := letterTensorLaur (RingHom.id E) C Y
  have hTInt : IsIntMat T := isIntMat_letterTensorLaur _ _ _ hC
  have hTRed : IsUnit (redMat T) := by
    change IsUnit (redMat (letterTensorLaur (RingHom.id E) C Y))
    rw [redMat_letterTensorLaur _ _ _ hC]
    exact hRed
  have ht := isUnit_truncMat (N := j + 1) (isIntUnit_of_isUnit_redMat hTInt hTRed)
  have h0 : IsUnit (divisionPencilTensor (RingHom.id E) C₀ Y) := by
    change IsUnit (divisionPencilTensor (RingHom.id E) (fun f => truncMat (j + 1) (C f)) Y)
    rw [divisionPencilTensor_truncMat]
    exact ht.map (Matrix.reindexRingEquiv E (tensorTruncEquiv (Fin s) (j + 1) h).symm)
  let e' := Equiv.prodCongr e (Equiv.refl (Fin h))
  have h1 : IsUnit (tensMat C' H) := by
    change IsUnit ((divisionPencilTensor (RingHom.id E) C₀ Y).submatrix e' e')
    exact h0.map (Matrix.reindexRingEquiv E e'.symm)
  obtain ⟨A', hA'⟩ := h1
  refine ⟨C', U'.row (), V'.col (), B', A', hA', ?_, ?_⟩
  · have hg : evalDivisionPencil coeffC C₀ magnusLetter * B₀ = 1 := by
      change evalDivisionPencil coeffC (fun f => truncMat (j + 1) (C f)) magnusLetter *
        truncMat (j + 1) B = 1
      rw [← truncMat_letterPencilLaur, ← truncMat_mul (isIntMat_letterPencilLaur C hC) hB,
        hAB, truncMat_one]
    change (evalDivisionPencil coeffC C₀ magnusLetter).submatrix e e * B₀.submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, hg, Matrix.submatrix_one_equiv]
  · have hc := laurCoeffMat_eq_trunc_output_mapL coeffC hU hB hV (Fin.last j)
    change _ = (U₀.map coeffC).submatrix id e * B₀.submatrix e e *
      (V₀.map coeffC).submatrix e id
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    exact hc

end Counting
