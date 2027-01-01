module

public import SchubertCounting.Paper.CountingThirdFlag

/-!
# Prefix solves

A *prefix solve* uses the first `l` block columns of a representative matrix `g`. Choose `l`
block rows `R` on which this prefix restricts to an invertible square, and multiply the prefix on
the right by the inverse of the square (`prefixSolve`). The resulting columns depend only on the
span of the prefix (`prefixSolve_eq_of_prefixCols_eq_mul`), in particular only on the flag
(`prefixSolve_mul_upper`). Any one of their blocks is an *observation* (`observation`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The first `l` block columns of `g`. -/
def prefixCols (g : Matrix (Fin n) (Fin n) Q) (l : ℕ) (hl : l ≤ n) : Matrix (Fin n) (Fin l) Q :=
  g.submatrix id (Fin.castLE hl)

/-- The square of the first `l` block columns of `g` on the block rows `R`. -/
def prefixSquare (g : Matrix (Fin n) (Fin n) Q) (l : ℕ) (hl : l ≤ n) (R : Fin l → Fin n) :
    Matrix (Fin l) (Fin l) Q :=
  g.submatrix R (Fin.castLE hl)

/-- **The prefix solve** of `g` with `l` columns on the rows `R`: the prefix multiplied on the
right by the inverse of the square on `R` (junk `0` when the square is not invertible). -/
noncomputable def prefixSolve (g : Matrix (Fin n) (Fin n) Q) (l : ℕ) (hl : l ≤ n)
    (R : Fin l → Fin n) : Matrix (Fin n) (Fin l) Q :=
  prefixCols g l hl * Ring.inverse (prefixSquare g l hl R)

/-- The data of an observation: a prefix length `l`, rows `R`, and the block at row `row` of the
normalized column `col`. -/
structure ObsData (n : ℕ) where
  /-- The prefix length. -/
  l : ℕ
  /-- The prefix fits. -/
  hl : l ≤ n
  /-- The chosen block rows. -/
  R : Fin l → Fin n
  /-- The block row read off. -/
  row : Fin n
  /-- The normalized column read off. -/
  col : Fin l

/-- **An observation**: one block of a prefix solve. -/
noncomputable def observation (O : ObsData n) (g : Matrix (Fin n) (Fin n) Q) : Q :=
  prefixSolve g O.l O.hl O.R O.row O.col

/-- A two-sided inverse is the ring inverse. -/
theorem ring_inverse_eq {M : Type*} [MonoidWithZero M] {x y : M} (h₁ : x * y = 1)
    (h₂ : y * x = 1) : Ring.inverse x = y := by
  have hu : IsUnit x := ⟨⟨x, y, h₁, h₂⟩, rfl⟩
  calc Ring.inverse x = Ring.inverse x * (x * y) := by rw [h₁, mul_one]
    _ = y := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- **The solve of a block of columns** `C` on the rows `R`: `C` multiplied on the right by the
inverse of its square on `R`. A prefix solve is the solve of the prefix. -/
noncomputable def solveCols {l : ℕ} (C : Matrix (Fin n) (Fin l) Q) (R : Fin l → Fin n) :
    Matrix (Fin n) (Fin l) Q :=
  C * Ring.inverse (C.submatrix R id)

/-- A prefix solve is the solve of the prefix. -/
theorem prefixSolve_eq_solveCols (g : Matrix (Fin n) (Fin n) Q) (l : ℕ) (hl : l ≤ n)
    (R : Fin l → Fin n) : prefixSolve g l hl R = solveCols (prefixCols g l hl) R := rfl

/-- **The normalized columns depend only on the span**: if `C₂ = C₁ β` with `β` invertible and
the square of `C₁` on `R` is invertible, then so is the square of `C₂`, and the two solves
agree. -/
theorem solveCols_mul {l : ℕ} {C₁ C₂ : Matrix (Fin n) (Fin l) Q} {R : Fin l → Fin n}
    {β β' : Matrix (Fin l) (Fin l) Q} (hββ : β * β' = 1) (hβ'β : β' * β = 1) (hC : C₂ = C₁ * β)
    (hu : IsUnit (C₁.submatrix R id)) :
    IsUnit (C₂.submatrix R id) ∧ solveCols C₂ R = solveCols C₁ R := by
  have hsq : C₂.submatrix R id = C₁.submatrix R id * β := by
    rw [hC]
    ext r c
    simp [Matrix.mul_apply]
  set S := C₁.submatrix R id
  set Si := Ring.inverse S
  have h1 : S * Si = 1 := Ring.mul_inverse_cancel _ hu
  have h2 : Si * S = 1 := Ring.inverse_mul_cancel _ hu
  have e1 : S * β * (β' * Si) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, hββ, Matrix.one_mul, h1]
  have e2 : β' * Si * (S * β) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Si, h2, Matrix.one_mul, hβ'β]
  refine ⟨hsq ▸ ⟨⟨_, _, e1, e2⟩, rfl⟩, ?_⟩
  rw [solveCols, hsq, ring_inverse_eq e1 e2, hC, Matrix.mul_assoc, ← Matrix.mul_assoc β,
    hββ, Matrix.one_mul]
  rfl

/-- **Prefix solves depend only on the span of the prefix**: if the prefix of `g₂` is the
prefix of `g₁` times an invertible matrix, and the square of `g₁` on `R` is invertible, then
so is the square of `g₂`, and the two prefix solves agree. -/
theorem prefixSolve_eq_of_prefixCols_eq_mul {g₁ g₂ : Matrix (Fin n) (Fin n) Q} {l : ℕ}
    {hl : l ≤ n} {R : Fin l → Fin n} {β β' : Matrix (Fin l) (Fin l) Q} (hββ : β * β' = 1)
    (hβ'β : β' * β = 1) (hpre : prefixCols g₂ l hl = prefixCols g₁ l hl * β)
    (hu : IsUnit (prefixSquare g₁ l hl R)) :
    IsUnit (prefixSquare g₂ l hl R) ∧ prefixSolve g₂ l hl R = prefixSolve g₁ l hl R :=
  solveCols_mul hββ hβ'β hpre hu

/-- The prefix of `g b`, for `b` upper triangular, is the prefix of `g` times the top left
block of `b`. -/
theorem prefixCols_mul_upper (g b : Matrix (Fin n) (Fin n) Q) (hb : IsUpper b) (l : ℕ)
    (hl : l ≤ n) :
    prefixCols (g * b) l hl = prefixCols g l hl * b.submatrix (Fin.castLE hl) (Fin.castLE hl) := by
  ext r c
  simp only [prefixCols, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
  refine (Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl) _ _
    (fun x hx => ?_) (fun x => rfl)).symm
  have : l ≤ x.val := by
    by_contra h
    exact hx ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩
  rw [hb _ _ (by simp [Fin.lt_def]; omega), mul_zero]

/-- **Prefix solves depend only on the flag**: right multiplication by `b ∈ B⁺` does not change
them, when the square of `g` is invertible. -/
theorem prefixSolve_mul_upper {g b : Matrix (Fin n) (Fin n) Q} (hb : InUpperBorel b) {l : ℕ}
    {hl : l ≤ n} {R : Fin l → Fin n} (hu : IsUnit (prefixSquare g l hl R)) :
    IsUnit (prefixSquare (g * b) l hl R) ∧ prefixSolve (g * b) l hl R = prefixSolve g l hl R := by
  obtain ⟨b', hb', hl', hr'⟩ := hb.exists_inv
  have key : ∀ x y : Matrix (Fin n) (Fin n) Q, IsUpper x → IsUpper y → x * y = 1 →
      x.submatrix (Fin.castLE hl) (Fin.castLE hl) * y.submatrix (Fin.castLE hl) (Fin.castLE hl)
        = 1 := by
    intro x y hx hy hxy
    have := prefixCols_mul_upper x y hy l hl
    rw [hxy] at this
    have h2 := congrArg (fun M => M.submatrix (Fin.castLE hl) id) this
    rw [← Matrix.submatrix_one_embedding (Fin.castLEEmb hl)]
    convert h2.symm using 1
    · rfl
    · rfl
  exact prefixSolve_eq_of_prefixCols_eq_mul (key b b' hb.1 hb'.1 hr') (key b' b hb'.1 hb.1 hl')
    (prefixCols_mul_upper g b hb.1 l hl) hu

end Counting
