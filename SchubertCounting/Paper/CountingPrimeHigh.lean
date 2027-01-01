module

public import SchubertCounting.Paper.CountingPrimeWord
public import SchubertCounting.Paper.CountingRankLeadingTest

/-!
# `E_0` is integral on the generators with a high initial exponent

Each incidence and `E_0` have entry orders at least `-M`. A generator
`(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j` has at most `s` inverse factors and, including the
observation, at most `s` other factors. The high initial exponent `g_*` exceeds `2s²M + sM`.

`IntAt c X` says that every entry of `X` has order at least `-c` (`π^c X` is integral). Bounds add
under products (`Counting.IntAt.mul`). If the entries of `E_0` and of the `A_f` have order at
least `-M` and those of `H⁻¹` at least `-B`, then `E_0` is integral on the generator of a word `w`
at a column `j` with `g_j ≥ M + |w| (B + M) + B` (`Counting.obs_anchorGen_int_high`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {D : Type*} [DivisionRing D]

/-- Every entry of `X` has order at least `-c`: `π^c X` is integral. -/
def IntAt {m n : Type*} (c : ℤ) (X : Matrix m n (Laur D)) : Prop :=
  ∀ i j, IsIntL (piPow c * X i j)

/-- `π^c x` is integral for larger `c`. -/
theorem isIntL_piPow_mul_le {c c' : ℤ} {x : Laur D} (h : IsIntL (piPow c * x)) (hc : c ≤ c') :
    IsIntL (piPow c' * x) := by
  have : (piPow c' : Laur D) * x = piPow (c' - c) * (piPow c * x) := by
    rw [← mul_assoc, piPow_mul, sub_add_cancel]
  rw [this]
  exact isIntL_mul (isIntL_piPow (by omega)) h

/-- Bounds may be weakened. -/
theorem IntAt.mono {m n : Type*} {c c' : ℤ} {X : Matrix m n (Laur D)} (h : IntAt c X)
    (hc : c ≤ c') : IntAt c' X :=
  fun i j => isIntL_piPow_mul_le (h i j) hc

/-- **Bounds add under products.** -/
theorem IntAt.mul {l m n : Type*} [Fintype m] {c d : ℤ} {X : Matrix l m (Laur D)}
    {Y : Matrix m n (Laur D)} (hX : IntAt c X) (hY : IntAt d Y) : IntAt (c + d) (X * Y) :=
  fun i j => by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine isIntL_sum _ fun t _ => ?_
    have e1 : (piPow d : Laur D) * (X i t * Y t j) = X i t * (piPow d * Y t j) := by
      rw [← mul_assoc (piPow d), piPow_comm d (X i t), mul_assoc]
    have : (piPow (c + d) : Laur D) * (X i t * Y t j) = (piPow c * X i t) * (piPow d * Y t j) := by
      rw [← piPow_mul, mul_assoc (piPow c), e1, ← mul_assoc (piPow c)]
    rw [this]
    exact isIntL_mul (hX i t) (hY t j)

/-- Right multiplication passes through the products of the generators. -/
theorem wordMat_mul_right {R : Type*} [Ring R] {ι κ κ' F : Type*} [Fintype ι]
    [Fintype κ] (Hi : Matrix ι ι R) (A : F → Matrix ι ι R) (w : List F) (M₀ : Matrix ι κ R)
    (N : Matrix κ κ' R) : wordMat Hi A w (M₀ * N) = wordMat Hi A w M₀ * N := by
  induction w generalizing M₀ with
  | nil => rfl
  | cons f w ih =>
    show wordMat Hi A w (Hi * (A f * (M₀ * N))) = wordMat Hi A w (Hi * (A f * M₀)) * N
    rw [← ih, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **Bounds along a generator**: each factor `H⁻¹ A_f` costs `B + M`. -/
theorem IntAt.word {ι κ F : Type*} [Fintype ι] {Hi : Matrix ι ι (Laur D)}
    {A : F → Matrix ι ι (Laur D)} {B M c : ℤ} (hHi : IntAt B Hi) (hA : ∀ f, IntAt M (A f))
    (w : List F) {M₀ : Matrix ι κ (Laur D)} (h₀ : IntAt c M₀) :
    IntAt (c + w.length * (B + M)) (wordMat Hi A w M₀) := by
  induction w generalizing c M₀ with
  | nil =>
    show IntAt _ M₀
    simpa using h₀
  | cons f w ih =>
    have h := ih ((hHi.mul ((hA f).mul h₀)))
    show IntAt _ (wordMat Hi A w (Hi * (A f * M₀)))
    convert h using 1
    rw [List.length_cons]
    push_cast
    ring

variable {k : Type} [Field k] {r s : ℕ} {F : Type} [Fintype F] (P : OptData k r s F)

omit [Fintype F] in
/-- **`E_0` is integral on the generators with a high initial exponent.** -/
theorem obs_anchorGen_int_high {t : ℕ} (E0 : Matrix (Fin t) (Fin s) (NCPoly k r))
    (e0 : Fin t → ℤ) {Hi : Matrix (Fin s) (Fin s) (Laur (SkewD k r))} {M B : ℤ}
    (hE : IntAt M (P.obsMat E0 e0)) (hA : ∀ f, IntAt M (P.rawMat k f)) (hHi : IntAt B Hi)
    (w : List F) (j : Fin s) (hg : M + (B + w.length * (B + M)) ≤ P.g j) (i : Fin t) :
    IsIntL ((P.obsMat E0 e0 *ᵥ P.anchorGen Hi w j) i) := by
  have hval : (P.obsMat E0 e0 *ᵥ P.anchorGen Hi w j) i =
      (P.obsMat E0 e0 * wordMat Hi (P.rawMat k) w Hi) i j * piPow (P.g j) := by
    rw [anchorGen_eq_wordMat, wordMat_mul_right]
    show (P.obsMat E0 e0 * (wordMat Hi (P.rawMat k) w Hi * P.sigmaMat)) i j = _
    rw [← Matrix.mul_assoc, OptData.sigmaMat, Matrix.mul_diagonal]
  have h := (hE.mul (hHi.word hA w hHi)) i j
  rw [hval, ← piPow_comm]
  exact isIntL_piPow_mul_le h hg

end Counting
