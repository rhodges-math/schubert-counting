module

public import SchubertCounting.Paper.CountingFPOptEchelonNormCode
public import SchubertCounting.Paper.CountingFPOptEchelonSysFP

/-!
# Exact reduced-basis entries in polynomial time

Choose the pivot rows by prefix rank, build the bordered system on those rows, and read
canonical entries of its output by the algorithm for systems affine in the signed letters.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP

variable {F : FieldCode} {G D : List Bool → ℕ} {A : (z : List Bool) → Fin (G z) → ℤ}
  (O : CanonOps F G D A)

/-- The augmented code using the first independent rows. -/
def echelonNormS (z σ : List Bool) (m p q : ℕ) : List Bool :=
  echelonNormSysCode F z σ (rankPivotSysIdx O z σ m p q) (G z) m p q

/-- Calculation of the reduced-basis bordered system is polynomial time. -/
theorem echelonNormS_FP (hG : UnaryFn G) (hD : UnaryFn D)
    {Z S : List Bool → List Bool} {M P Q : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q) :
    (fun w => echelonNormS O (Z w) (S w) (M w) (P w) (Q w)) ∈ FP :=
  echelonNormSysCode_FP F hZ hS (hG.comp hZ) hM hP hQ
    (rankPivotSysIdx_unary O hG hD (mem_FP_comp pairFst_mem_FP hZ)
      (mem_FP_comp pairFst_mem_FP hS) hM.lift hP.lift hQ.lift UnaryFn.index)

/-- The augmented code uses exactly the first independent rows of the original output. -/
theorem echelonNormS_eq {z : List Bool} {m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin q) (Fin p))
    (hD : widthD (G z) (m + p) ≤ D z)
    {Qi : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) (A z))}
    (h₁ : sys.square (A z) * Qi = 1) (h₂ : Qi * sys.square (A z) = 1)
    (hB : rightRank (sys.outMat (A z) * Qi * sys.inMat (A z)) = q) :
    echelonNormS O z (sysCode F z sys) m p q =
      sysCode F z (echelonNormSys sys (echelonRows (sys.outMat (A z) * Qi * sys.inMat (A z)) hB)) :=
  echelonNormSysCode_eq F sys _ (fun t ht => rankPivotSysIdx_eq O sys hD h₁ h₂ hB ⟨t, ht⟩)

/-- Canonical code of the indicated entry of the reduced column basis. -/
def echelonNormEntryS (z σ : List Bool) (m p q i j : ℕ) : List Bool :=
  O.outputEntryS z (echelonNormS O z σ m p q) (m + q) p q i j

end Counting.OptFP
