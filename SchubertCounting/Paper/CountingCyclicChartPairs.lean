module

public import SchubertCounting.Paper.CountingFormulaSetup

/-! # The unique chart coordinates of a flag pair -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

variable {n : ℕ} {K : Type*} [Field K]

/-- The two flag representatives associated to a parameter column. -/
def chartFlagPair (a a' z : Equiv.Perm (Fin n)) (q : Fin (numParams a a' z) → K) :
    Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K :=
  (chartMatrix a z (xPart (paramCount a z) q), chartMatrix a' z (yPart (paramCount a z) q))

/-- The relation on flag representatives is symmetric. -/
theorem SameFlagPair.symm {p p' : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K}
    (h : SameFlagPair p p') : SameFlagPair p' p := by
  obtain ⟨⟨B, hB, h₁⟩, ⟨C, hC, h₂⟩⟩ := h
  obtain ⟨Bi, hBi, -, hBi'⟩ := hB.exists_inv
  obtain ⟨Ci, hCi, -, hCi'⟩ := hC.exists_inv
  exact ⟨⟨Bi, hBi, by rw [h₁, Matrix.mul_assoc, hBi', Matrix.mul_one]⟩,
    ⟨Ci, hCi, by rw [h₂, Matrix.mul_assoc, hCi', Matrix.mul_one]⟩⟩

/-- Nonzero chart parameters are determined by the two flag classes. -/
theorem chartFlagPair_params_eq {a a' z : Equiv.Perm (Fin n)}
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    {q q' : Fin (numParams a a' z) → K} (hq : ∀ i, q i ≠ 0) (hq' : ∀ i, q' i ≠ 0)
    (h : SameFlagPair (chartFlagPair a a' z q) (chartFlagPair a a' z q')) : q = q' := by
  obtain ⟨⟨B, hB, h₁⟩, ⟨C, hC, h₂⟩⟩ := h
  refine eq_of_parts (dx := paramCount a z) (fun j hj => ?_) (fun j hj => ?_)
  · exact (chart_params_eq ha (isUnit_xPart hq) (isUnit_xPart hq') hB h₁ j hj).symm
  · exact (chart_params_eq ha' (isUnit_yPart hq) (isUnit_yPart hq') hC h₂ j
      (by unfold numParams at hj; omega)).symm

/-- A solution pair covered by both open charts gives a chart solution whose
representatives are in the same two flag classes. -/
theorem exists_chartSolution_of_flagPair {a a' z : Equiv.Perm (Fin n)}
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    {T F G : Matrix (Fin n) (Fin n) K} (hs : IsPairSolution a a' z T F G)
    {x y : ℕ → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hc : SameFlagPair (chartMatrix a z x, chartMatrix a' z y) (F, G)) :
    ∃ q, ChartSolution a a' z T q ∧ SameFlagPair (F, G) (chartFlagPair a a' z q) := by
  obtain ⟨-, -, b, hb, he⟩ := hs
  obtain ⟨⟨B, hB, hFB⟩, ⟨C, hC, hGC⟩⟩ := hc
  change F = chartMatrix a z x * B at hFB
  change G = chartMatrix a' z y * C at hGC
  let dx := paramCount a z
  let q : Fin (numParams a a' z) → K := fun i => if i.val < dx then x i else y (i.val - dx)
  have hqx : chartMatrix a z (xPart dx q) = chartMatrix a z x := by
    rw [chartMatrix_eq ha, chartMatrix_eq ha, shearX_congr a z (q := xPart dx q) (q' := x)
      fun j hj => ?_]
    have hj' : j < dx := hj
    have hBound : j < numParams a a' z := by unfold numParams; omega
    simp [xPart, q, hBound, hj']
  have hqy : chartMatrix a' z (yPart dx q) = chartMatrix a' z y := by
    rw [chartMatrix_eq ha', chartMatrix_eq ha', shearX_congr a' z (q := yPart dx q) (q' := y)
      fun j hj => ?_]
    have hBound : dx + j < numParams a a' z := by unfold numParams; omega
    simp [yPart, q, hBound, show ¬ (dx + j < dx) by omega]
  have hq (i : Fin (numParams a a' z)) : q i ≠ 0 := by
    unfold q
    split_ifs
    · exact hx _
    · exact hy _
  obtain ⟨bi, hbi, -, hb'⟩ := hb.exists_inv
  obtain ⟨Ci, hCi, -, hC'⟩ := hC.exists_inv
  have hsol : ChartSolution a a' z T q := by
    refine ⟨hq, B * bi * Ci, (hB.mul hbi).mul hCi, ?_⟩
    change T * chartMatrix a' z (yPart dx q) = chartMatrix a z (xPart dx q) * (B * bi * Ci)
    rw [hqx, hqy]
    symm
    calc chartMatrix a z x * (B * bi * Ci) = F * bi * Ci := by
          rw [hFB]; simp only [Matrix.mul_assoc]
      _ = T * (G * Ci) := by
        rw [he]; simp only [Matrix.mul_assoc, hb', Matrix.one_mul]
      _ = T * chartMatrix a' z y := by rw [hGC, Matrix.mul_assoc, hC', Matrix.mul_one]
  refine ⟨q, hsol, SameFlagPair.symm ?_⟩
  exact ⟨⟨B, hB, hFB.trans (congrArg (· * B) hqx.symm)⟩,
    ⟨C, hC, hGC.trans (congrArg (· * C) hqy.symm)⟩⟩

end Counting
