module

public import SchubertCounting.Paper.CountingPerturbCyclicBorder

/-!
# Integrality of the rows of `U⁻¹`

Row `r` of `U⁻¹` kills the first `n-r` columns of `g`. The bottom row of the inverse of the
bordered square contains the required entries of `U⁻¹`, and the block matching rule gives
integral relative coefficients.

A block row `X` (entries over a commutative ring) with `X Ñ` equal to the identity block at the
last block column is the last block row of `Ñ⁻¹` (`row_eq_inv`). For the perturbed bordered
square `Ñ = blockPert (borderSq T R cs) B`, the block matching rule then makes every entry of such
a row integral after division by its scalar center `N⁻¹ (last, x)`, and zero where that center is
zero (`border_row_integral`). The row `r` of the perturbed `U⁻¹` on the rows `r, …, n` is such a
row: it kills the first `n-r` block columns, and its diagonal block is `I_h`.
-/

@[expose] public section

namespace Counting

open Finset Equiv MvPowerSeries

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n k h : ℕ}

/-- A block row solving `X Ñ = (I_h at the last block column)` is the last block row of
`Ñ⁻¹`. -/
theorem row_eq_inv {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix (Fin h × ι) (Fin h × ι) A} (hN : IsUnit N.det) (l : ι)
    {X : Matrix (Fin h) (Fin h × ι) A}
    (hX : X * N = Matrix.of fun a y => if y = (a, l) then 1 else 0) (a : Fin h)
    (y : Fin h × ι) :
    X a y = N⁻¹ (a, l) y := by
  classical
  have e : X = X * N * N⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hN,
    Matrix.mul_one]
  rw [e, hX, Matrix.mul_apply, sum_eq_single (a, l)]
  · simp
  · intro z _ hz; simp [hz]
  · intro hz; exact absurd (mem_univ _) hz

/-- **Rows of `U⁻¹`.** A block row `X` with `X Ñ` the identity block at the last block column, for
the perturbed bordered square `Ñ`, has integral entries relative to the scalar centers
`N⁻¹ (last, x)`, and zero entries where these vanish. -/
theorem border_row_integral {T : Matrix (Fin n) (Fin n) K} (hT : IsMongeTarget v T)
    {R cs : Fin (k + 1) → Fin n} (hR : StrictMono R) (hc : StrictMono cs)
    (hex : ∃ ρ : Perm (Fin (k + 1)), matchCost v (borderSq T R cs) ρ ≠ ⊤)
    {B : Fin (k + 1) → Fin (k + 1) → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB : ∀ i j a b, B i j a b ∈ intSeries v σ) (hB0 : ∀ i j, (B i j).map constantCoeff = 1)
    {X : Matrix (Fin h) (Fin h × Fin (k + 1)) (MvPowerSeries σ K)}
    (hX : X * blockPert (borderSq T R cs) B =
      Matrix.of fun a y => if y = (a, Fin.last k) then 1 else 0)
    (a b : Fin h) (x : Fin (k + 1)) :
    ((borderSq T R cs)⁻¹ (Fin.last k) x = 0 → X a (b, x) = 0) ∧
      ((borderSq T R cs)⁻¹ (Fin.last k) x ≠ 0 →
        C (((borderSq T R cs)⁻¹ (Fin.last k) x)⁻¹) * X a (b, x) ∈ intSeries v σ) := by
  obtain ⟨σ₀, hσ₀⟩ := isUniqueLeast_border hT hR hc hex
  obtain ⟨w, -, hdw⟩ := exists_det_blockPert hσ₀ hB hB0
  have hunit : IsUnit (blockPert (borderSq T R cs) B).det := IsUnit.of_mul_eq_one _ hdw
  rw [row_eq_inv hunit (Fin.last k) hX a (b, x)]
  exact inv_blockPert hσ₀ hB hB0 (cofUnique_border hT hR hc) a b (Fin.last k) x

end Counting
