module

public import SchubertCounting.Paper.CountingCyclicReadChart
public import SchubertCounting.Paper.CountingPerturbConjDiag

/-! # Diagonal conjugation in the two scalar charts -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SeriesFields IterPuiseux

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {K : Type*} [Field K]

/-- The shear root of a coordinate in the combined parameter column. -/
def parameterRoot (a a' z : Equiv.Perm (Fin n)) (i : Fin (numParams a a' z)) : Fin n × Fin n :=
  if h : i.val < paramCount a z then chartRoot a z ⟨i.val, h⟩ else
    chartRoot a' z ⟨i.val - paramCount a z, by have := i.isLt; unfold numParams at this; omega⟩

/-- Multiplication of each shear parameter by its diagonal character. -/
def diagonalChartParams (a a' z : Equiv.Perm (Fin n)) (d : Fin n → K)
    (q : Fin (numParams a a' z) → K) : Fin (numParams a a' z) → K :=
  fun i => d (parameterRoot a a' z i).1 * q i * (d (parameterRoot a a' z i).2)⁻¹

private theorem diagonal_mul_inverse_diagonal (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    diagonal d * diagonal (fun i => (d i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hd i))

/-- The first chart representative changes by left diagonal multiplication and
a compensating right diagonal. -/
theorem diagonalChartParams_firstMatrix (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (d : Fin n → K) (hd : ∀ i, d i ≠ 0) (q : Fin (numParams a a' z) → K) :
    diagonal d * chartMatrix a z (xPart (paramCount a z) q) =
      chartMatrix a z (xPart (paramCount a z) (diagonalChartParams a a' z d q)) *
        diagonal (fun i => d (z i)) := by
  rw [diagonal_mul_chartMatrix ha d (fun i => (d i)⁻¹) (fun i => inv_mul_cancel₀ (hd i))]
  congr 1
  apply chartMatrix_congr' ha
  intro j hj
  have hqj : j < numParams a a' z := by unfold numParams; omega
  simp only [xPart, diagonalChartParams, parameterRoot, conjChart, hj, hqj, and_self, ↓reduceDIte]

/-- The second chart has the same right diagonal in its flag coordinates. -/
theorem diagonalChartParams_secondMatrix (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (d : Fin n → K) (hd : ∀ i, d i ≠ 0) (q : Fin (numParams a a' z) → K) :
    diagonal d * chartMatrix a' z (yPart (paramCount a z) q) =
      chartMatrix a' z (yPart (paramCount a z) (diagonalChartParams a a' z d q)) *
        diagonal (fun i => d (z i)) := by
  rw [diagonal_mul_chartMatrix ha' d (fun i => (d i)⁻¹) (fun i => inv_mul_cancel₀ (hd i))]
  congr 1
  apply chartMatrix_congr' ha'
  intro j hj
  have hqj : paramCount a z + j < numParams a a' z := by unfold numParams; omega
  have hNo : ¬ (paramCount a z + j < paramCount a z) := by omega
  simp only [yPart, diagonalChartParams, parameterRoot, conjChart, hqj, hj, hNo, ↓reduceDIte,
    Nat.add_sub_cancel_left]

/-- The same diagonal change on both flags conjugates the incidence target. -/
theorem ChartSolution.diagonal_conjugate {g : Matrix (Fin n) (Fin n) K}
    {q : Fin (numParams a a' z) → K} (hq : ChartSolution a a' z g q)
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a') (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    ChartSolution a a' z (diagonal d * g * diagonal (fun i => (d i)⁻¹))
      (diagonalChartParams a a' z d q) := by
  obtain ⟨hq0, B, hB, h⟩ := hq
  let qd := diagonalChartParams a a' z d q
  let dx := paramCount a z
  let D := diagonal d
  let Di := diagonal fun i => (d i)⁻¹
  let E := diagonal fun i => d (z i)
  let Ei := diagonal fun i => (d (z i))⁻¹
  let X := chartMatrix a z (xPart dx q)
  let Y := chartMatrix a' z (yPart dx q)
  let Xd := chartMatrix a z (xPart dx qd)
  let Yd := chartMatrix a' z (yPart dx qd)
  have hDi : Di * D = 1 := mul_eq_one_symm (diagonal_mul_inverse_diagonal d hd)
  have hE : E * Ei = 1 := diagonal_mul_inverse_diagonal (fun i => d (z i)) (fun i => hd (z i))
  have hEb : InUpperBorel E := inUpperBorel_diagonal_units fun i => (hd (z i)).isUnit
  have hEib : InUpperBorel Ei :=
      inUpperBorel_diagonal_units fun i => (inv_ne_zero (hd (z i))).isUnit
  have hX : D * X = Xd * E := diagonalChartParams_firstMatrix ha d hd q
  have hY : D * Y = Yd * E := diagonalChartParams_secondMatrix ha' d hd q
  refine ⟨fun i => mul_ne_zero (mul_ne_zero (hd _) (hq0 i)) (inv_ne_zero (hd _)),
    E * B * Ei, (hEb.mul hB).mul hEib, ?_⟩
  change (D * g * Di) * Yd = Xd * (E * B * Ei)
  calc
    _ = ((D * g * Di) * Yd) * (E * Ei) := by rw [hE, Matrix.mul_one]
    _ = D * g * (Di * (Yd * E)) * Ei := by simp only [Matrix.mul_assoc]
    _ = D * (g * Y) * Ei :=
        by rw [← hY, ← Matrix.mul_assoc Di D, hDi, Matrix.one_mul, Matrix.mul_assoc D g]
    _ = _ := by
      rw [show g * Y = X * B from h, ← Matrix.mul_assoc D X, hX]
      simp only [Matrix.mul_assoc]

/-- The value of a chart coordinate shifts by the difference of the diagonal
values at its shear root. -/
theorem valVec_diagonalChartParams (d : Fin n → IterPuiseux b) (hd : ∀ i, d i ≠ 0)
    (q : Fin (numParams a a' z) → IterPuiseux b) (hq : ∀ i, q i ≠ 0)
    (i : Fin (numParams a a' z)) :
    valVec b (diagonalChartParams a a' z d q i) =
      valVec b (d (parameterRoot a a' z i).1) + valVec b (q i) -
        valVec b (d (parameterRoot a a' z i).2) := by
  rw [diagonalChartParams, valVec_mul b (mul_ne_zero (hd _) (hq i)) (inv_ne_zero (hd _)),
    valVec_mul b (hd _) (hq i), valVec_inv b (hd _), sub_eq_add_neg]

/-- Conjugating a lower valued target shifts its lower values by the differences
of the corresponding row and column diagonal values. -/
theorem IsValuedTarget.diagonal_conjugate
    {ω : LowerPos n → Fin b → ℚ} {g : Matrix (Fin n) (Fin n) (IterPuiseux b)}
    (hg : IsValuedTarget ω g) (d : Fin n → IterPuiseux b) (hd : ∀ i, d i ≠ 0) :
    IsValuedTarget (fun e => valVec b (d e.row) + ω e - valVec b (d e.col))
      (diagonal d * g * diagonal (fun i => (d i)⁻¹)) := by
  refine ⟨fun i j hij => by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hg.1 i j hij, mul_zero, zero_mul],
    fun e => ?_⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have he := (hg.2 e).1
  refine ⟨mul_ne_zero (mul_ne_zero (hd _) he) (inv_ne_zero (hd _)), ?_⟩
  change _ = valVec b (d e.row) + ω e - valVec b (d e.col)
  rw [valVec_mul b (mul_ne_zero (hd _) he) (inv_ne_zero (hd _)), valVec_mul b (hd _) he,
    valVec_inv b (hd _), (hg.2 e).2, sub_eq_add_neg]

end Counting
