module

public import SchubertCounting.Paper.CountingProbePairUpdateXCore
public import SchubertCounting.Paper.CountingProbePairBlocksSecond
public import SchubertCounting.Paper.CountingProbePairRunDouble
public import SchubertCounting.Paper.CountingTwoListPairOrder

/-! # The scaled pencil `π^d A_α` (proof of Proposition 8.35)

The proof of Proposition 8.35 works with the scaled pencil `π^d A_α`: the scaling multiplies
the inverse by `π^{-d}`, so the `(r, c)` block of its inverse has minimum entry order zero and
is given modulo `π^k` by the table (8.36); and applying (8.3) to it gives `π^{d+ε_0} A_{α'}`.

* `minOrd_piScale`: `π^j M` has minimum entry order `minOrd M + j`.
* `inverse_diag_mul`: `(π^j X)⁻¹ = X⁻¹ π^{-j}`; `yArray_piScale`, `xArray_piScale`: the arrays
  of the inverse of a scaled pencil.
* `coeff_of_isTable`: the table holds the coefficients of `π^{-d} M` below `k`.
* `bitPencil_fixedX`: (8.3) applied to `π^d A_α(S_X, ·)` with the bits of the second list gives
  `π^{d+ε_0} A_{α'}(S_X, ·)`.
* `pqBlock_pairPencil`: the `(r, c)` block of `A_α(S_X, S_Y)⁻¹` is the array of the inverse of
  the pencil of size `pt` evaluated at `S_Y`, in rows `(r, i)` and columns `(c, j)`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

noncomputable section

variable {K : Type} [Field K]

section MinOrd

variable {D : Type} [DivisionRing D]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem withTop_eq_of_le_iff' {x y : WithTop ℤ}
    (h : ∀ n : ℤ, (n : WithTop ℤ) ≤ x ↔ (n : WithTop ℤ) ≤ y) : x = y := by
  induction x using WithTop.recTopCoe with
  | top =>
    induction y using WithTop.recTopCoe with
    | top => rfl
    | coe m =>
      have h1 := (h (m + 1)).mp le_top
      rw [WithTop.coe_le_coe] at h1
      omega
  | coe m =>
    induction y using WithTop.recTopCoe with
    | top =>
      have h1 := (h (m + 1)).mpr le_top
      rw [WithTop.coe_le_coe] at h1
      omega
    | coe k =>
      have h1 := (h m).mp le_rfl
      have h2 := (h k).mpr le_rfl
      rw [WithTop.coe_le_coe] at h1 h2
      rw [le_antisymm h2 h1]

/-- **`π^j M` has minimum entry order `minOrd M + j`.** -/
theorem minOrd_piScale (j : ℤ) (M : Matrix ι κ (Laur D)) :
    minOrd (piScale j M) = minOrd M + (j : WithTop ℤ) := by
  refine withTop_eq_of_le_iff' fun n => ?_
  have h1 := OrderMin.isIntMat_piScale_iff_minOrd (-n) (piScale j M)
  have h2 := OrderMin.isIntMat_piScale_iff_minOrd (j - n) M
  rw [piScale_piScale_add, neg_neg, show -n + j = j - n by ring] at h1
  rw [neg_sub] at h2
  rw [← h1, h2]
  induction (minOrd M) using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe]
    omega

end MinOrd

section Inverse

variable {D : Type} [DivisionRing D] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem diag_mul_diag_neg (j : ℤ) :
    (diagonal fun _ : ι => (piPow j : Laur D)) * diagonal (fun _ => piPow (-j)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext _
  rw [piPow_mul, add_neg_cancel, piPow_zero]

private theorem mul_diag_neg (j : ℤ) (Y : Matrix ι ι (Laur D)) :
    Y * diagonal (fun _ => piPow (-j)) = piScale (-j) Y := by
  refine Matrix.ext fun x y => ?_
  rw [mul_diagonal, ← piPow_comm]
  rfl

/-- **`(π^j X)⁻¹ = π^{-j} X⁻¹`.** -/
theorem inverse_diag_mul (j : ℤ) (X : Matrix ι ι (Laur D)) :
    Ring.inverse (diagonal (fun _ => piPow j) * X) = piScale (-j) (Ring.inverse X) := by
  have hd : IsUnit (diagonal fun _ : ι => (piPow j : Laur D)) := isUnit_piPow_diag j
  by_cases hX : IsUnit X
  · have hU := hd.mul hX
    have h1 : diagonal (fun _ => piPow j) * X * (Ring.inverse X * diagonal (fun _ => piPow (-j)))
        = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, Ring.mul_inverse_cancel _ hX, Matrix.one_mul,
        diag_mul_diag_neg]
    calc Ring.inverse (diagonal (fun _ => piPow j) * X)
        = Ring.inverse (diagonal (fun _ => piPow j) * X) * (diagonal (fun _ => piPow j) * X *
          (Ring.inverse X * diagonal (fun _ => piPow (-j)))) := by rw [h1, Matrix.mul_one]
      _ = Ring.inverse X * diagonal (fun _ => piPow (-j)) := by
          rw [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ hU, Matrix.one_mul]
      _ = piScale (-j) (Ring.inverse X) := mul_diag_neg j _
  · have hU : ¬ IsUnit (diagonal (fun _ => piPow j) * X) := fun h => hX (by
      have h2 := (isUnit_piPow_diag (D := D) (n := ι) (-j)).mul h
      rwa [← Matrix.mul_assoc, diagonal_mul_diagonal, show (fun _ : ι => (piPow (-j) : Laur D) *
        piPow j) = fun _ => 1 from funext fun _ => by rw [piPow_mul, neg_add_cancel, piPow_zero],
        diagonal_one, Matrix.one_mul] at h2)
    rw [Ring.inverse_non_unit _ hX, Ring.inverse_non_unit _ hU]
    refine Matrix.ext fun x y => ?_
    simp [piScale]

end Inverse

section Arrays

variable {m a p q : ℕ}

/-- **The array of the inverse of a scaled pencil**: scaling by `π^j` multiplies it by
`π^{-j}`. -/
theorem yArray_piScale (B : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K))
    (S : Fin m → Matrix (Fin q) (Fin q) K) (j : ℤ) (ρ γ : Fin p → Fin a) :
    yArray (Ring.inverse (tensMat (fun l => piScale j (B l)) (optLetter S))) ρ γ =
      piScale (-j) (yArray (Ring.inverse (tensMat B (optLetter S))) ρ γ) := by
  rw [tensMat_piScale, inverse_diag_mul]
  rfl

/-- The same for the arrays of the first list. -/
theorem xArray_piScale (B : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur K))
    (S : Fin m → Matrix (Fin p) (Fin p) K) (j : ℤ) (ρ γ : Fin q → Fin a) :
    xArray (Ring.inverse (tensMat (fun l => piScale j (B l)) (optLetter S))) ρ γ =
      piScale (-j) (xArray (Ring.inverse (tensMat B (optLetter S))) ρ γ) := by
  rw [tensMat_piScale, inverse_diag_mul]
  rfl

/-- A table of `M` holds the coefficients of `π^{-d} M` below `k`, and `π^{-d} M` is integral
(the matrix (8.36)). -/
theorem coeff_of_isTable {ι : Type*} [Fintype ι] {k : ℕ} {T : PTable K ι}
    {M : Matrix ι ι (Laur K)} (hT : IsTable k T M) :
    IsIntMat (piScale (-T.ord) M) ∧
      ∀ t < k, T.coeff t = laurCoeffMat (piScale (-T.ord) M) t := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [isIntMat_iff_minOrd, minOrd_piScale, hT.2.1, ← WithTop.coe_add, add_neg_cancel]
    rfl
  · rw [hT.2.2 t ht]
    refine Matrix.ext fun x y => ?_
    change coeffL (M x y) _ = coeffL (piPow (-T.ord) * M x y) t
    rw [coeffL_piPow_mul, sub_neg_eq_add, add_comm]

end Arrays

section Pencils

variable {mF mG t p q : ℕ}

private theorem piPow_mul_C (u v : ℤ) (c : Laur K) :
    piPow u * (c * piPow v) = c * piPow (u + v) := by
  rw [← mul_assoc, piPow_comm, mul_assoc, piPow_mul]

/-- **(8.3) for the second list applied to `π^d A_α(S_X, ·)`**: if `α'` agrees with `α` on
the first list and `α'_{m_F+j} + ε_0 = α_{m_F+j} + ε_j`, the bit change gives
`π^{d+ε_0} A_{α'}(S_X, ·)`. -/
theorem bitPencil_fixedX (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α α' : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K) (d : ℤ)
    (ε : Option (Fin mG) → Bool) (hX : ∀ i, α' (.inl i) = α (.inl i))
    (hY : ∀ j, α' (.inr j) + (ε none).toNat = α (.inr j) + (ε (some j)).toNat) :
    bitPencil ε (fun l => piScale d (fixedXPencil C α SX l)) =
      fun l => piScale (d + (ε none).toNat) (fixedXPencil C α' SX l) := by
  funext l
  cases l with
  | none =>
    have hv : ∀ l' : Option (Fin mF), OrderPrice.valuedCoefficients C α (l'.map Sum.inl) =
        OrderPrice.valuedCoefficients C α' (l'.map Sum.inl) := fun l' => by
      cases l' with
      | none => rfl
      | some i => simp [OrderPrice.valuedCoefficients, hX]
    have he : fixedXPencil C α SX none = fixedXPencil C α' SX none := by
      simp only [fixedXPencil, fixedXCoeffs, passiveXCoeffs, hv]
    rw [bitPencil, piScale_piScale_add, he, add_comm]
  | some j =>
    refine Matrix.ext fun x y => ?_
    simp only [bitPencil, piScale, fixedXPencil, fixedXCoeffs, passiveXCoeffs,
      OrderPrice.valuedCoefficients, Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Option.elim]
    split_ifs
    · simp only [piPow_mul_C]
      congr 2
      have := hY j
      omega
    · simp

/-- **The `(r, c)` block of `A_α(S_X, S_Y)⁻¹`** is the array of `N(S_Y)⁻¹`, `N` the pencil of
size `pt` with `S_X` fixed, in the rows `(r, i)` and columns `(c, j)`. -/
theorem pqBlock_pairPencil (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K)
    (SY : Fin mG → Matrix (Fin q) (Fin q) K) (r c : Fin t) :
    pqBlock (Ring.inverse (pairPencil C α SX SY)) r c =
      yArray (Ring.inverse (tensMat (fixedXPencil C α SX) (optLetter SY)))
        (fun i => finProdFinEquiv (r, i)) (fun j => finProdFinEquiv (c, j)) := by
  unfold pairPencil
  rw [inverse_submatrix_equiv]
  rfl

end Pencils

end

end Counting.ProbePair
