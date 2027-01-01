module

public import SchubertCounting.Paper.CountingChartsInverse

/-!
# Readability is an open condition for `h = 1`

Over a field `K` (block size `h = 1`), readability with the data of the parameter recovery is the
nonvanishing of one polynomial in the entries of the representative: the product of the
determinants of the prefix squares and of the numerators (adjugate form) of the first
observations (`isReadable_iff`). So the readable representatives form the open subset of
`R_{a,z}` where this polynomial does not vanish.
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial BruhatIntervals BruhatIntervals.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The generic matrix: its entry `(r, c)` is the variable `x_{rc}`. -/
noncomputable def genericMat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  fun r c => X (r, c)

/-- Evaluation of a polynomial in the entries at the matrix `g`. -/
noncomputable def evalAt (g : Matrix (Fin n) (Fin n) K) : MvPolynomial (Fin n × Fin n) K →+* K :=
  MvPolynomial.eval fun p => g p.1 p.2

/-- The determinant of the prefix square of the data `O`, as a polynomial. -/
noncomputable def squarePoly (O : ObsData n) : MvPolynomial (Fin n × Fin n) K :=
  (prefixSquare (genericMat (K := K)) O.l O.hl O.R).det

/-- The numerator of the observation `O`: the prefix times the adjugate of the square. -/
noncomputable def obsPoly (O : ObsData n) : MvPolynomial (Fin n × Fin n) K :=
  (prefixCols (genericMat (K := K)) O.l O.hl *
    (prefixSquare (genericMat (K := K)) O.l O.hl O.R).adjugate) O.row O.col

/-- The readability polynomial of a pair of data. -/
noncomputable def readPoly (P : ObsData n × ObsData n) : MvPolynomial (Fin n × Fin n) K :=
  squarePoly P.1 * squarePoly P.2 * obsPoly P.1

/-- The prefix square of the generic matrix evaluates to the prefix square. -/
theorem map_prefixSquare_generic (g : Matrix (Fin n) (Fin n) K) (O : ObsData n) :
    (evalAt g).mapMatrix (prefixSquare (genericMat (K := K)) O.l O.hl O.R) =
      prefixSquare g O.l O.hl O.R := by
  ext; simp [prefixSquare, evalAt, genericMat]

/-- The determinant polynomial evaluates to the determinant of the prefix square. -/
theorem evalAt_squarePoly (g : Matrix (Fin n) (Fin n) K) (O : ObsData n) :
    evalAt g (squarePoly O) = (prefixSquare g O.l O.hl O.R).det := by
  rw [squarePoly, RingHom.map_det, map_prefixSquare_generic]

/-- The numerator polynomial evaluates to the numerator of the observation. -/
theorem evalAt_obsPoly (g : Matrix (Fin n) (Fin n) K) (O : ObsData n) :
    evalAt g (obsPoly O) =
      (prefixCols g O.l O.hl * (prefixSquare g O.l O.hl O.R).adjugate) O.row O.col := by
  have h1 : (prefixCols (genericMat (K := K)) O.l O.hl).map (evalAt g) =
      prefixCols g O.l O.hl := by
    ext; simp [prefixCols, evalAt, genericMat]
  have h2 : (prefixSquare (genericMat (K := K)) O.l O.hl O.R).adjugate.map (evalAt g) =
      (prefixSquare g O.l O.hl O.R).adjugate := by
    rw [← map_prefixSquare_generic g O, ← RingHom.map_adjugate]; rfl
  change ((prefixCols (genericMat (K := K)) O.l O.hl *
    (prefixSquare (genericMat (K := K)) O.l O.hl O.R).adjugate).map (evalAt g)) O.row O.col = _
  rw [Matrix.map_mul, h1, h2]

/-- Over a field an observation is the numerator divided by the determinant. -/
theorem observation_eq_div (g : Matrix (Fin n) (Fin n) K) (O : ObsData n) :
    observation O g = (prefixSquare g O.l O.hl O.R).det⁻¹ * evalAt g (obsPoly O) := by
  rw [evalAt_obsPoly, observation, prefixSolve, ← Matrix.nonsing_inv_eq_ringInverse,
    Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

/-- **Readability is the nonvanishing of one polynomial.** -/
theorem isReadable_iff (g : Matrix (Fin n) (Fin n) K) (P : ObsData n × ObsData n) :
    IsReadable P g ↔ evalAt g (readPoly P) ≠ 0 := by
  rw [readPoly, map_mul, map_mul, evalAt_squarePoly, evalAt_squarePoly, IsReadable,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, observation_eq_div]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact mul_ne_zero (mul_ne_zero h1 h2) (right_ne_zero_of_mul h3)
  · intro h
    obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
    exact ⟨h1, h2, mul_ne_zero (inv_ne_zero h1) h3⟩

/-- `R_{a,z}` is stable under right multiplication by `B⁺`. -/
theorem InRichardson.mul_upper {a z : Equiv.Perm (Fin n)} {g b : Matrix (Fin n) (Fin n) K}
    (hg : InRichardson a z g) (hb : InUpperBorel b) : InRichardson a z (g * b) := by
  obtain ⟨hup, X, b₀, hX, hb₀, rfl⟩ := hg
  exact ⟨hup.mul_upper hb, X, b₀ * b, hX, hb₀.mul hb, by simp only [Matrix.mul_assoc]⟩

end Counting
