module

public import SchubertCounting.Paper.CountingFPOptNormalizeSysMath
public import SchubertCounting.Paper.CountingFPOptColumnSys
public import SchubertCounting.Paper.CountingFPOptEchelonNorm

/-!
# Normalizing an arbitrary rectangular system

Select a basis of the output by restricting the input columns. Normalize that basis
by adjoining its pivot equations. When the original output represents a matrix over
a smaller division ring, the normalized output also represents a matrix over it.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix SkewFields

variable {K E : Type*} [Field K] [DivisionRing E] {g m p q : ℕ}
  (S : LinSystem K (Fin g) (Fin m) (Fin q) (Fin p))

/-- Restrict a system to the input columns of its selected basis. -/
noncomputable def basisInputSys (B : Matrix (Fin p) (Fin q) E) :
    LinSystem K (Fin g) (Fin m) (Fin (rightRank B)) (Fin p) :=
  pickInputSys S (fun j => some (colBasisIdx B j))

/-- Select independent columns and normalize them on their first independent rows. -/
noncomputable def normalizeBasisSys (B : Matrix (Fin p) (Fin q) E) :
    LinSystem K (Fin g) (Fin (m + rightRank B)) (Fin (rightRank B)) (Fin p) :=
  echelonNormSys (basisInputSys S B) (normalizeBasisRows B)

/-- The restricted system's output is precisely the selected basis matrix. -/
theorem basisInputSys_output (a : Fin g → ℤ)
    (Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)) :
    let B := S.outMat a * Qi * S.inMat a
    (basisInputSys S B).outMat a * Qi * (basisInputSys S B).inMat a = selectedBasisMatrix B := by
  dsimp only [basisInputSys]
  rw [pickInputSys_output]
  rfl

/-- For any inverse of the selected minor, the normalized system realizes multiplication
of the selected columns by that inverse. -/
theorem normalizeBasisSys_output (a : Fin g → ℤ)
    {Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)}
    (h₁ : S.square a * Qi = 1) (h₂ : Qi * S.square a = 1) :
    let B := S.outMat a * Qi * S.inMat a
    ∀ {Mi : Matrix (Fin (rightRank B)) (Fin (rightRank B)) (SeriesField K (Fin g) a)},
      (selectedBasisMatrix B).submatrix (normalizeBasisRows B) id * Mi = 1 →
      Mi * (selectedBasisMatrix B).submatrix (normalizeBasisRows B) id = 1 →
      ∃ Ri, (normalizeBasisSys S B).square a * Ri = 1 ∧
        Ri * (normalizeBasisSys S B).square a = 1 ∧
        (normalizeBasisSys S B).outMat a * Ri * (normalizeBasisSys S B).inMat a =
          selectedBasisMatrix B * Mi := by
  intro B Mi hM₁ hM₂
  have hC : (basisInputSys S B).outMat a * Qi * (basisInputSys S B).inMat a =
      selectedBasisMatrix B := basisInputSys_output S a Qi
  have hm₁ : ((basisInputSys S B).outMat a * Qi * (basisInputSys S B).inMat a).submatrix
      (normalizeBasisRows B) id * Mi = 1 := by rw [hC, hM₁]
  have hm₂ : Mi * ((basisInputSys S B).outMat a * Qi * (basisInputSys S B).inMat a).submatrix
      (normalizeBasisRows B) id = 1 := by rw [hC, hM₂]
  obtain ⟨Ri, hr₁, hr₂, ho⟩ := echelonNormSys_realizes (basisInputSys S B)
    (normalizeBasisRows B) a h₁ h₂ hm₁ hm₂
  refine ⟨Ri, hr₁, hr₂, ?_⟩
  change (echelonNormSys (basisInputSys S B) (normalizeBasisRows B)).outMat a * Ri *
    (echelonNormSys (basisInputSys S B) (normalizeBasisRows B)).inMat a = _
  rw [ho, hC]

/-- The normalized system output represents an echelon basis of the original range over
the given division ring. -/
theorem normalizedBasisSys_of_map (a : Fin g → ℤ)
    {Qi : Matrix (Fin m) (Fin m) (SeriesField K (Fin g) a)}
    (h₁ : S.square a * Qi = 1) (h₂ : Qi * S.square a = 1)
    (φ : E →+* SeriesField K (Fin g) a) (A : Matrix (Fin p) (Fin q) E)
    (hA : S.outMat a * Qi * S.inMat a = A.map φ) :
    let B := S.outMat a * Qi * S.inMat a
    let T := normalizeBasisSys S B
    ∃ (Ri : Matrix (Fin (m + rightRank B)) (Fin (m + rightRank B)) (SeriesField K (Fin g) a))
      (N : Matrix (Fin p) (Fin (rightRank B)) E),
      T.square a * Ri = 1 ∧ Ri * T.square a = 1 ∧
        IsNormalizedBasisOf A N (normalizeBasisRows B) ∧ T.outMat a * Ri * T.inMat a = N.map φ := by
  intro B T
  change B = A.map φ at hA
  have hn := normalizeBasisMatrix_of_map φ A
  dsimp only at hn
  rw [← hA] at hn
  obtain ⟨N, Mi, hM₁, hM₂, hn, hN⟩ := hn
  obtain ⟨Ri, hr₁, hr₂, ho⟩ := normalizeBasisSys_output S a h₁ h₂ hM₁ hM₂
  exact ⟨Ri, N, hr₁, hr₂, hn, ho.trans hN.symm⟩

end Counting.OptFP
