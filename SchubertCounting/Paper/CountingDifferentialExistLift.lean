module

public import SchubertCounting.Paper.CountingDifferentialUnique
public import SchubertCounting.Paper.CountingLocalChartInj

/-!
# Solutions of the linearized system are tangent vectors (the differential identity)

A solution `(δg, ξ, δb, δU, δV, δc)` of the linearized system of the three charts (`LinTangent`)
with `δg` lower is the `ε`-part of a point over the dual numbers `R[ε]`: the point with target
`g + ε δg`, factors `U + ε δU`, `τ + ε δτ`, `V + ε δV`, `b + ε δb`, `c + ε δc`, and every block
`q` of `Q` moved to `(1 + ε ξ) q` (`ChartPoint.dualPoint`). This is the converse of
`IsTangentAt.linTangent`: the equations over `R[ε]` are the equations at the point (value) and
the linearized equations (`ε`-part).
-/

@[expose] public section

namespace Counting

open Matrix DualNumber BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The block `B + ε δB` over `R[ε]`. -/
def dualBlk (B δB : Matrix (Fin h) (Fin h) R) : Matrix (Fin h) (Fin h) (DualNumber R) :=
  liftBlk B + (ε : DualNumber R) • liftBlk δB

/-- The block matrix `M + ε δM` over `R[ε]`. -/
def dualMat (M δM : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R)) :=
  Matrix.of fun r c => dualBlk (M r c) (δM r c)

omit [CommRing R] in
/-- Blocks over `R[ε]` are determined by their value and `ε`-part. -/
theorem blk_ext_dual {A B : Matrix (Fin h) (Fin h) (DualNumber R)}
    (h1 : fstBlk A = fstBlk B) (h2 : epsBlk A = epsBlk B) : A = B := by
  ext x y
  · exact congrFun (congrFun h1 x) y
  · exact congrFun (congrFun h2 x) y

/-- The value of `B + ε δB` is `B`. -/
@[simp] theorem fstBlk_dualBlk (B δB : Matrix (Fin h) (Fin h) R) :
    fstBlk (dualBlk B δB) = B := by
  ext x y; simp [dualBlk, fstBlk, liftBlk, TrivSqZeroExt.algebraMap_eq_inl]

/-- The `ε`-part of `B + ε δB` is `δB`. -/
@[simp] theorem epsBlk_dualBlk (B δB : Matrix (Fin h) (Fin h) R) :
    epsBlk (dualBlk B δB) = δB := by
  ext x y; simp [dualBlk, epsBlk, liftBlk, TrivSqZeroExt.algebraMap_eq_inl]

/-- `0 + ε 0 = 0`. -/
@[simp] theorem dualBlk_zero : dualBlk (0 : Matrix (Fin h) (Fin h) R) 0 = 0 :=
  blk_ext_dual (by simp) (by simp)

/-- `1 + ε 0 = 1`. -/
@[simp] theorem dualBlk_one : dualBlk (1 : Matrix (Fin h) (Fin h) R) 0 = 1 :=
  blk_ext_dual (by simp) (by simp)

/-- The value of `M + ε δM` is `M`. -/
@[simp] theorem fstMat_dualMat (M δM : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    fstMat (dualMat M δM) = M := by
  ext r c : 2; simp [fstMat, dualMat]

/-- The `ε`-part of `M + ε δM` is `δM`. -/
@[simp] theorem epsMat_dualMat (M δM : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    epsMat (dualMat M δM) = δM := by
  ext r c : 2; simp [epsMat, dualMat]

/-- `B + ε δB` is invertible when `B` is. -/
theorem isUnit_dualBlk {B : Matrix (Fin h) (Fin h) R} (hB : IsUnit B)
    (δB : Matrix (Fin h) (Fin h) R) : IsUnit (dualBlk B δB) := by
  obtain ⟨u, rfl⟩ := hB
  refine ⟨⟨dualBlk u.val δB, dualBlk u.inv (-(u.inv * δB * u.inv)), ?_, ?_⟩, rfl⟩
  · refine blk_ext_dual ?_ ?_
    · simp [fstBlk_mul]
    · rw [epsBlk_mul]
      simp only [fstBlk_dualBlk, epsBlk_dualBlk, epsBlk_one]
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u.val_inv,
        Matrix.one_mul, neg_add_cancel]
  · refine blk_ext_dual ?_ ?_
    · simp [fstBlk_mul]
    · rw [epsBlk_mul]
      simp only [fstBlk_dualBlk, epsBlk_dualBlk, epsBlk_one]
      rw [Matrix.neg_mul, Matrix.mul_assoc, u.inv_val, Matrix.mul_one, add_neg_cancel]

/-- `M + ε δM` is lower triangular for `M`, `δM` lower triangular. -/
theorem isLowerTri_dualMat {M δM : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : IsLowerTri M) (hδ : IsLowerTri δM) : IsLowerTri (dualMat M δM) := fun r c hrc => by
  simp [dualMat, hM r c hrc, hδ r c hrc]

/-- `b + ε δb ∈ B⁺` for `b ∈ B⁺` and `δb` upper. -/
theorem inUpperBorel_dualMat {M δM : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : InUpperBorel M) (hδ : IsUpper δM) : InUpperBorel (dualMat M δM) :=
  ⟨fun r c hcr => by simp [dualMat, hM.1 r c hcr, hδ r c hcr],
    fun k => isUnit_dualBlk (hM.2 k) _⟩

/-- `U + ε δU` is upper unitriangular for `U` upper unitriangular and `δU` strictly upper. -/
theorem isUpperUni_dualMat {M δM : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hM : IsUpperUni M) (hδ : IsStrictUpperTri δM) : IsUpperUni (dualMat M δM) :=
  ⟨fun r c hcr => by simp [dualMat, hM.1 r c hcr, hδ r c hcr.le],
    fun k => by simp [dualMat, hM.2 k, hδ k k le_rfl]⟩

/-- `(1 + ε ξ) q = q + ε ξ q`. -/
theorem one_add_eps_mul_liftBlk (ξ B : Matrix (Fin h) (Fin h) R) :
    (1 + (ε : DualNumber R) • liftBlk ξ) * liftBlk B = dualBlk B (ξ * B) := by
  refine blk_ext_dual ?_ ?_
  · rw [fstBlk_mul, show (1 + (ε : DualNumber R) • liftBlk ξ) = dualBlk 1 ξ by
      rw [dualBlk, show liftBlk (1 : Matrix (Fin h) (Fin h) R) = 1 by simp [liftBlk]]]
    simp
  · rw [epsBlk_mul, show (1 + (ε : DualNumber R) • liftBlk ξ) = dualBlk 1 ξ by
      rw [dualBlk, show liftBlk (1 : Matrix (Fin h) (Fin h) R) = 1 by simp [liftBlk]]]
    simp

/-- The value of a chart with moved parameters. -/
theorem fstMat_chartMatrix_vary (a z : Equiv.Perm (Fin n)) (q ξ : ℕ → Matrix (Fin h) (Fin h) R) :
    fstMat (chartMatrix a z (varyParams q ξ)) = chartMatrix a z q :=
  fstMat_factorProd _ _ _ _

/-- The variation of a chart with moved parameters. -/
theorem epsMat_chartMatrix_vary (a z : Equiv.Perm (Fin n)) (q ξ : ℕ → Matrix (Fin h) (Fin h) R) :
    epsMat (chartMatrix a z (varyParams q ξ)) =
      chartDiff (insertionWord a) (scanChoices a z) q ξ :=
  epsMat_factorProd _ _ _ _

/-- **The point over `R[ε]` of a solution of the linearized system.** -/
def ChartPoint.dualPoint (p : ChartPoint R n h a a' z)
    {δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hδT : IsLowerTri δT)
    {ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    {δb δU δV δc : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hb : IsUpper δb)
    (hU : IsStrictUpperTri δU) (hV : IsStrictUpperTri δV) (hc : IsUpper δc)
    (e1 : δT * p.gB + p.T * p.dB ξ = p.dA ξ * p.b + p.gA * δb)
    (e2 : p.dA ξ = δU * p.gC * p.c + p.U * p.dC ξ * p.c + p.U * p.gC * δc)
    (e3 : δT = δU * permBlock Fin.revPerm * p.τ * p.V +
      p.U * permBlock Fin.revPerm * p.dTau ξ * p.V + p.U * permBlock Fin.revPerm * p.τ * δV) :
    ChartPoint (DualNumber R) n h a a' z where
  x := varyParams p.x (outX ξ)
  y := varyParams p.y (outY ξ)
  ζ := varyParams p.ζ (outZ ξ)
  T := dualMat p.T δT
  U := dualMat p.U δU
  τ := dualMat p.τ (p.dTau ξ)
  V := dualMat p.V δV
  b := dualMat p.b δb
  c := dualMat p.c δc
  unit_x := isUnit_varyParams p.unit_x _
  unit_y := isUnit_varyParams p.unit_y _
  unit_ζ := isUnit_varyParams p.unit_ζ _
  lower := isLowerTri_dualMat p.lower hδT
  borel_b := inUpperBorel_dualMat p.borel_b hb
  pair := by
    refine mat_ext_dual ?_ ?_
    · simp only [fstMat_mul, fstMat_dualMat, fstMat_chartMatrix_vary]
      exact p.pair
    · simp only [epsMat_mul, fstMat_dualMat, epsMat_dualMat, fstMat_chartMatrix_vary,
        epsMat_chartMatrix_vary]
      simp only [ChartPoint.dA, ChartPoint.dB] at e1
      rw [add_comm, e1, add_comm]
  upper_U := isUpperUni_dualMat p.upper_U hU
  diag_τ := by
    refine ⟨fun r c hrc => ?_, fun k => isUnit_dualBlk (p.diag_τ.2 k) _⟩
    simp [dualMat, ChartPoint.dTau, p.diag_τ.1 r c hrc, diagonal_apply_ne _ hrc]
  upper_V := isUpperUni_dualMat p.upper_V hV
  factor := by
    refine mat_ext_dual ?_ ?_
    · simp only [fstMat_mul, fstMat_dualMat, fstMat_permBlock]
      exact p.factor
    · simp only [epsMat_mul, fstMat_mul, fstMat_dualMat, epsMat_dualMat, fstMat_permBlock,
        epsMat_permBlock, Matrix.mul_zero, zero_add]
      rw [e3]
      simp only [Matrix.add_mul, Matrix.mul_assoc]
      abel
  borel_c := inUpperBorel_dualMat p.borel_c hc
  third := by
    refine mat_ext_dual ?_ ?_
    · simp only [fstMat_mul, fstMat_dualMat, fstMat_chartMatrix_vary]
      exact p.third
    · simp only [epsMat_mul, fstMat_mul, fstMat_dualMat, epsMat_dualMat, fstMat_chartMatrix_vary,
        epsMat_chartMatrix_vary]
      simp only [ChartPoint.dA, ChartPoint.dC] at e2
      rw [e2]
      simp only [Matrix.add_mul, Matrix.mul_assoc]
      abel

end Counting
