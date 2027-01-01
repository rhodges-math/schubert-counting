module

public import SchubertCounting.Paper.CountingFPOptNormalizeSys
public import SchubertCounting.Paper.CountingFPOptColumnFP
public import SchubertCounting.Paper.CountingFPOptEchelonNormFP

/-!
# Normalizing arbitrary rectangular system codes in polynomial time

The output rank gives the number of columns to retain. Prefix rank tests find the
independent columns and the first independent rows of that basis. The augmented system
then returns the reduced column basis.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP

variable {F : FieldCode} {G D : List Bool → ℕ} {A : (z : List Bool) → Fin (G z) → ℤ}
  (O : CanonOps F G D A)

/-- Number of columns of the normalized basis. -/
def normalizeBasisRankS (z σ : List Bool) (m p q : ℕ) : ℕ :=
  O.rankS z σ m p q

/-- Retain only the independent input columns, in order. -/
def basisInputSysS (z σ : List Bool) (m p q : ℕ) : List Bool :=
  pickInputSysCode F z σ (colPivotSysIdx O z σ m p q) (G z) m p q
    (normalizeBasisRankS O z σ m p q)

/-- Row index of a pivot in the normalized basis. -/
def normalizeBasisRowS (z σ : List Bool) (m p q j : ℕ) : ℕ :=
  rankPivotSysIdx O z (basisInputSysS O z σ m p q) m p (normalizeBasisRankS O z σ m p q) j

/-- The system code of the normalized basis. It has `m + rank` states and `rank` inputs. -/
def normalizeBasisSysS (z σ : List Bool) (m p q : ℕ) : List Bool :=
  echelonNormS O z (basisInputSysS O z σ m p q) m p (normalizeBasisRankS O z σ m p q)

/-- The number of basis columns is computed in polynomial time in unary. -/
theorem normalizeBasisRankS_unary (hG : UnaryFn G) (hD : UnaryFn D)
    {Z S : List Bool → List Bool} {M P Q : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    UnaryFn fun w => normalizeBasisRankS O (Z w) (S w) (M w) (P w) (Q w) :=
  O.rankS_unary hG hD hZ hS hM hP hQ

/-- Selecting the basis input columns is polynomial time. -/
theorem basisInputSysS_FP (hG : UnaryFn G) (hD : UnaryFn D)
    {Z S : List Bool → List Bool} {M P Q : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    (fun w => basisInputSysS O (Z w) (S w) (M w) (P w) (Q w)) ∈ FP :=
  pickInputSysCode_FP hZ hS (hG.comp hZ) hM hP hQ
    (normalizeBasisRankS_unary O hG hD hZ hS hM hP hQ)
    (fun hJ => colPivotSysIdx_unary O hG hD (mem_FP_comp pairFst_mem_FP hZ)
      (mem_FP_comp pairFst_mem_FP hS) hM.lift hP.lift hQ.lift hJ)

/-- Each normalized pivot row is computed in polynomial time in unary. -/
theorem normalizeBasisRowS_unary (hG : UnaryFn G) (hD : UnaryFn D)
    {Z S : List Bool → List Bool} {M P Q J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hJ : UnaryFn J) :
    UnaryFn fun w => normalizeBasisRowS O (Z w) (S w) (M w) (P w) (Q w) (J w) :=
  rankPivotSysIdx_unary O hG hD hZ (basisInputSysS_FP O hG hD hZ hS hM hP hQ) hM hP
    (normalizeBasisRankS_unary O hG hD hZ hS hM hP hQ) hJ

section Correctness

variable {z : List Bool} {m p q : ℕ}
  (S : LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin q) (Fin p))
  (hD : widthD (G z) (m + p) ≤ D z)
  {Qi : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) (A z))}
  (h₁ : S.square (A z) * Qi = 1) (h₂ : Qi * S.square (A z) = 1)

include hD h₁ h₂

/-- The coded basis count is the rank of the mathematical output. -/
theorem normalizeBasisRankS_eq :
    normalizeBasisRankS O z (sysCode F z S) m p q =
      rightRank (S.outMat (A z) * Qi * S.inMat (A z)) :=
  O.rankS_eq S hD h₁ h₂

/-- The selected-input code is the code of the mathematical basis selection. -/
theorem basisInputSysS_eq :
    let B := S.outMat (A z) * Qi * S.inMat (A z)
    basisInputSysS O z (sysCode F z S) m p q = sysCode F z (basisInputSys S B) := by
  intro B
  let idx := colPivotSysIdx O z (sysCode F z S) m p q
  have he : (pickFinColumn idx : Fin (rightRank B) → _) = fun j => some (colBasisIdx B j) := by
    funext j
    have hj : idx j = (colBasisIdx B j).val := colPivotSysIdx_eq O S hD h₁ h₂ j
    simp only [pickFinColumn, hj, dite_eq_left (colBasisIdx B j).isLt]
  rw [basisInputSysS, normalizeBasisRankS_eq O S hD h₁ h₂, pickInputSysCode_eq, he]
  rfl

omit hD h₁ h₂ in
private theorem basisInputSys_rank (a : Fin (G z) → ℤ)
    (Q : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) a)) :
    let B := S.outMat a * Q * S.inMat a
    let V := basisInputSys S B
    rightRank (V.outMat a * Q * V.inMat a) = rightRank B :=
  (congrArg rightRank (basisInputSys_output S a Q)).trans (colBasis_full _)

omit hD h₁ h₂ in
private theorem basisInputSys_rows (a : Fin (G z) → ℤ)
    (Q : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) a)) :
    let B := S.outMat a * Q * S.inMat a
    let V := basisInputSys S B
    echelonRows (V.outMat a * Q * V.inMat a) (basisInputSys_rank S a Q) = normalizeBasisRows B := by
  intro B V
  funext j
  exact Fin.ext (congrArg (fun M => rankPivotIdx (rowPrefixRank M) p j.val)
    (basisInputSys_output S a Q))

/-- The coded pivot is the corresponding mathematical pivot of the selected basis. -/
theorem normalizeBasisRowS_eq :
    let B := S.outMat (A z) * Qi * S.inMat (A z)
    ∀ j : Fin (rightRank B),
      normalizeBasisRowS O z (sysCode F z S) m p q j.val = (normalizeBasisRows B j).val := by
  intro B j
  let V := basisInputSys S B
  rw [normalizeBasisRowS, basisInputSysS_eq O S hD h₁ h₂, normalizeBasisRankS_eq O S hD h₁ h₂,
    rankPivotSysIdx_eq O V hD h₁ h₂ (basisInputSys_rank S (A z) Qi) j,
    basisInputSys_rows S (A z) Qi]

end Correctness

end Counting.OptFP
