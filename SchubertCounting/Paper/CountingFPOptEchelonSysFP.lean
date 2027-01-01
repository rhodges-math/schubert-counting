module

public import SchubertCounting.Paper.CountingFPOptEchelonSys
public import SchubertCounting.Paper.CountingFPOptEchelonFP

/-!
# The echelon pivot index on a linear-system code

The prefix-rank test applies the existing system rank algorithm to the masked output map.
This gives the precise pivot index used to form the inverse minor.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields SkewFP

variable {F : FieldCode} {G D : List Bool → ℕ} {A : (z : List Bool) → Fin (G z) → ℤ}
  (O : CanonOps F G D A)

/-- The rank query for a prefix of the output of a coded linear system. -/
def rowPrefixRankS (z σ : List Bool) (m p q t : ℕ) : ℕ :=
  O.rankS z (rowPrefixSysCode F z σ (G z) m p q t) m p q

/-- The prefix rank query is polynomial time. -/
theorem rowPrefixRankS_unary (hG : UnaryFn G) (hD : UnaryFn D)
    {Z S : List Bool → List Bool} {M P Q T : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hT : UnaryFn T) :
    UnaryFn fun w => rowPrefixRankS O (Z w) (S w) (M w) (P w) (Q w) (T w) :=
  O.rankS_unary hG hD hZ (rowPrefixSysCode_FP F hZ hS (hG.comp hZ) hM hP hQ hT) hM hP hQ

/-- The query returns exactly the rank of the prefix of the system output. -/
theorem rowPrefixRankS_eq {z : List Bool} {m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin q) (Fin p)) (t : ℕ)
    (hD : widthD (G z) (m + p) ≤ D z)
    {Qi : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) (A z))}
    (h₁ : sys.square (A z) * Qi = 1) (h₂ : Qi * sys.square (A z) = 1) :
    rowPrefixRankS O z (sysCode F z sys) m p q t =
      rowPrefixRank (sys.outMat (A z) * Qi * sys.inMat (A z)) t := by
  rw [rowPrefixRankS, rowPrefixSysCode_eq, O.rankS_eq (rowPrefixSys sys t) hD h₁ h₂,
    rowPrefixSys_output, rowPrefixRank]

/-- The index of the chosen pivot row of a coded linear-system output. -/
def rankPivotSysIdx (z σ : List Bool) (m p q j : ℕ) : ℕ :=
  rankPivotIdx (rowPrefixRankS O z σ m p q) p j

/-- Each selected row index is computed in polynomial time in unary. -/
theorem rankPivotSysIdx_unary (hG : UnaryFn G) (hD : UnaryFn D)
    {Z S : List Bool → List Bool} {M P Q J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hS : S ∈ FP) (hM : UnaryFn M) (hP : UnaryFn P) (hQ : UnaryFn Q)
    (hJ : UnaryFn J) :
    UnaryFn fun w => rankPivotSysIdx O (Z w) (S w) (M w) (P w) (Q w) (J w) :=
  rankPivotIdx_unary hP hJ
    (rowPrefixRankS_unary O hG hD (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hS)
      hM.lift hP.lift hQ.lift UnaryFn.index)

/-- The computed pivot is the corresponding first independent row of the system output. -/
theorem rankPivotSysIdx_eq {z : List Bool} {m p q : ℕ}
    (sys : LinSystem (F.K z) (Fin (G z)) (Fin m) (Fin q) (Fin p))
    (hD : widthD (G z) (m + p) ≤ D z)
    {Qi : Matrix (Fin m) (Fin m) (SeriesField (F.K z) (Fin (G z)) (A z))}
    (h₁ : sys.square (A z) * Qi = 1) (h₂ : Qi * sys.square (A z) = 1)
    (hB : rightRank (sys.outMat (A z) * Qi * sys.inMat (A z)) = q) (j : Fin q) :
    rankPivotSysIdx O z (sysCode F z sys) m p q j.val =
      (echelonRows (sys.outMat (A z) * Qi * sys.inMat (A z)) hB j).val :=
  rankPivotIdx_eq_echelonRows _ hB (fun t _ => rowPrefixRankS_eq O sys t hD h₁ h₂) j

end Counting.OptFP
