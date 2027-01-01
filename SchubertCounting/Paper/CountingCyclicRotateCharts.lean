module

public import SchubertCounting.Paper.CountingCyclicFlagRotation
public import SchubertCounting.Paper.CountingCyclicValuedSolutions
public import SchubertCounting.Paper.CountingCyclicChartPairs

/-! # Rotation on chart solutions -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ} {K : Type*} [Field K]

/-- The relation on flag representatives is transitive. -/
theorem SameFlagPair.trans
    {p q r : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K}
    (hpq : SameFlagPair p q) (hqr : SameFlagPair q r) : SameFlagPair p r := by
  obtain ⟨⟨B, hB, h₁⟩, ⟨C, hC, h₂⟩⟩ := hpq
  obtain ⟨⟨B', hB', h₁'⟩, ⟨C', hC', h₂'⟩⟩ := hqr
  exact ⟨⟨B * B', hB.mul hB', by rw [h₁', h₁, Matrix.mul_assoc]⟩,
    ⟨C * C', hC.mul hC', by rw [h₂', h₂, Matrix.mul_assoc]⟩⟩

/-- The rotated flag pair determines the original flag pair because its second
flag determines the original first flag. -/
theorem sameFlagPair_of_rotated {a a' z : Equiv.Perm (Fin n)}
    {g U F G F' G' : Matrix (Fin n) (Fin n) K}
    (hg : IsLowerTri g) (hd : ∀ i, g i i ≠ 0)
    (h : IsPairSolution a a' z g F G) (h' : IsPairSolution a a' z g F' G')
    (hs : SameFlagPair (rotatedFlagPair g U F) (rotatedFlagPair g U F')) :
    SameFlagPair (F, G) (F', G') := by
  let P : Matrix (Fin n) (Fin n) K := permBlock Fin.revPerm
  let D := diagonal fun i => g i i
  let Di := diagonal fun i => (g i i)⁻¹
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have hDDi : D * Di = 1 := by
    change diagonal (fun i => g i i) * diagonal (fun i => (g i i)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hd i))
  obtain ⟨C, hC, hRot⟩ := hs.2
  change Di * (P * F') = (Di * (P * F)) * C at hRot
  have hRecover (X : Matrix (Fin n) (Fin n) K) : P * (D * (Di * (P * X))) = X := by
    rw [← Matrix.mul_assoc D Di, hDDi, Matrix.one_mul, ← Matrix.mul_assoc P P, hPP, Matrix.one_mul]
  have hF : F' = F * C := by
    calc F' = P * (D * (Di * (P * F'))) := (hRecover F').symm
      _ = (P * (D * (Di * (P * F)))) * C := by
        rw [hRot]
        simp only [Matrix.mul_assoc]
      _ = F * C := by rw [hRecover]
  have hgUnit : IsUnit g := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isLowerTriangular _ hg, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  obtain ⟨-, -, B, hB, he⟩ := h
  obtain ⟨-, -, B', hB', he'⟩ := h'
  obtain ⟨Bi', hBi', -, hBi⟩ := hB'.exists_inv
  have hG : Ring.inverse g * F = G * B := by
    rw [he]
    simp only [← Matrix.mul_assoc, Ring.inverse_mul_cancel g hgUnit, Matrix.one_mul]
  have hG' : Ring.inverse g * F' = G' * B' := by
    rw [he']
    simp only [← Matrix.mul_assoc, Ring.inverse_mul_cancel g hgUnit, Matrix.one_mul]
  refine ⟨⟨C, hC, hF⟩, ⟨B * C * Bi', (hB.mul hC).mul hBi', ?_⟩⟩
  calc G' = (Ring.inverse g * F') * Bi' := by rw [hG', Matrix.mul_assoc, hBi, Matrix.mul_one]
    _ = G * (B * C * Bi') := by
      rw [hF, ← Matrix.mul_assoc (Ring.inverse g) F, hG]
      simp only [Matrix.mul_assoc]

/-- A chart solution of a balanced valued problem rotates to a solution in both
open charts of the new problem. -/
theorem exists_rotated_chartSolution (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    {ω : LowerPos n → Fin b → ℚ} {g U τ V : Matrix (Fin n) (Fin n) (IterPuiseux b)}
    (hg : IsValuedTarget ω g) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    (hFac : IsFactor g U τ V)
    {q : Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)) → IterPuiseux b}
    (hq : ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) g q) :
    let aR := Fin.revPerm * v
    let bR := Fin.revPerm * (Fin.revPerm * w)
    let zR := Fin.revPerm * (Fin.revPerm * u)
    ∃ r, ChartSolution aR bR zR (rotatedTarget g U) r ∧
      SameFlagPair (chartFlagPair aR bR zR r)
        (rotatedFlagPair g U
            (chartFlagPair (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) q).1) := by
  have hPair :=
      isPairSolution_of_chartSolution (bruhatLE_rev_mul_iff.mpr hu) (bruhatLE_rev_mul_iff.mpr hv) hq
  have hRot := isPairSolution_rotated (fun i => (hg.2 (LowerPos.mk i i le_rfl)).1) hFac hPair
  have hFirst := bruhatLE_of_inRichardson hRot.1
  have hSecond := bruhatLE_of_inRichardson hRot.2.1
  have hCount := pairCount_of_valuedTarget v (Fin.revPerm * w) (Fin.revPerm * u)
    (length_balanced_rotated u v w hbal) (rotatedTarget_valued hg hm hFac)
        (rotPosVal_linearIndependent hω)
    (bruhatLE_rev_mul_iff.mp hFirst) (bruhatLE_rev_mul_iff.mp hSecond)
  obtain ⟨x, y, hx, hy, hCovered⟩ := hCount.2 _ _ hRot
  obtain ⟨r, hr, hRep⟩ := exists_chartSolution_of_flagPair hFirst hSecond hRot hx hy hCovered
  exact ⟨r, hr, hRep.symm⟩

end Counting
