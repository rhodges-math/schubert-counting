module

public import SchubertCounting.Paper.CountingFixedJoinGradeBorder

/-! # The bit gain of an ordinary affine determinant and its scalar border -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix MvPolynomial Finset HahnSeries

section Affine

variable {k σ ι m n : Type*} [Field k] [Fintype ι]

local notation "R" => LaurentSeries k
local notation "P" => MvPolynomial σ R

/-- The ordinary split matrix, with each variable assigned to its active letter. -/
noncomputable def ordinaryAffine (C : Option ι → Matrix m m R) (x : ι → m → m → σ) :
    Matrix m m P :=
  Matrix.of fun i j => MvPolynomial.C (C none i j) + ∑ l,
      MvPolynomial.C (C (some l) i j) * X (x l i j)

/-- Multiply the selected coefficients, including the whole constant coefficient, by the
uniformizer. -/
noncomputable def ordinaryBitCoeffs (b : Option ι → Bool) (C : Option ι → Matrix m m R) :
    Option ι → Matrix m m R :=
  fun l => Matrix.of fun i j => single ((b l).toNat : ℤ) (1 : k) * C l i j

/-- The unscaled ordinary split entries are affine polynomials. -/
theorem ordinaryAffine_degree (C : Option ι → Matrix m m R) (x : ι → m → m → σ) (i j : m) :
    ((ordinaryAffine C x) i j).totalDegree ≤ 1 := by
  change (MvPolynomial.C (C none i j) +
    ∑ l, MvPolynomial.C (C (some l) i j) * X (x l i j)).totalDegree ≤ 1
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (totalDegree_mul _ _).trans (by simp)

variable [Fintype m] [DecidableEq m]

/-- The affine coefficient update factors by the bit on the constant term and grades
the active variables by the corresponding differences of bits. -/
theorem ordinaryAffine_bit_eq (C : Option ι → Matrix m m R) (x : ι → m → m → σ)
    (letter : σ → ι) (hx : ∀ l i j, letter (x l i j) = l) (b : Option ι → Bool) :
    ordinaryAffine (ordinaryBitCoeffs b C) x =
      (MvPolynomial.C (single ((b none).toNat : ℤ) (1 : k)) : P) •
        (gradeScale (fun i => (b (some (letter i))).toNat - ((b none).toNat : ℤ))).mapMatrix
          (ordinaryAffine C x) := by
  refine Matrix.ext fun i j => ?_
  simp only [ordinaryAffine, Matrix.of_apply, ordinaryBitCoeffs, Matrix.smul_apply, smul_eq_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply, map_add, map_sum, map_mul, gradeScale_C,
    gradeScale_X, hx, mul_add, Finset.mul_sum]
  rw [← map_mul MvPolynomial.C]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  let c₀ : ℤ := (b none).toNat
  let c₁ : ℤ := (b (some l)).toNat
  have he : (MvPolynomial.C (single c₀ (1 : k)) : P) * MvPolynomial.C (single (c₁ - c₀) (1 : k)) =
      MvPolynomial.C (single c₁ (1 : k)) := by
    rw [← map_mul, HahnSeries.single_mul_single, one_mul, add_sub_cancel]
  calc
    _ = ((MvPolynomial.C (single c₁ (1 : k)) : P) * MvPolynomial.C (C (some l) i j)) *
        X (x l i j) := by
      rw [← map_mul]
    _ = _ := by
      rw [← he]
      ring

variable [Fintype n] [DecidableEq n]

/-- For the square, the bit leaves the determinant support fixed and increases the
ordinary determinant order by at most the number of split square rows. -/
theorem ordinaryAffine_det_bit (C : Option ι → Matrix m m R) (x : ι → m → m → σ)
    (letter : σ → ι) (hx : ∀ l i j, letter (x l i j) = l) (b : Option ι → Bool) :
    let P₀ := (ordinaryAffine C x).det
    let P₁ := (ordinaryAffine (ordinaryBitCoeffs b C) x).det
    P₁.support = P₀.support ∧ gaussFun (addVal ℤ k) P₀ ≤ gaussFun (addVal ℤ k) P₁ ∧
      gaussFun (addVal ℤ k) P₁ ≤ gaussFun (addVal ℤ k) P₀ + (Fintype.card m : ℤ) := by
  dsimp only
  rw [ordinaryAffine_bit_eq C x letter hx b, det_affine_grade]
  apply affineGradeScale_gauss
  simpa only [Nat.mul_one] using
      CostChange.totalDegree_det_le (ordinaryAffine C x) (ordinaryAffine_degree C x)

/-- The zero-corner scalar border has the same support before and after the digit and a
Gauss-order increase bounded by its number of selected square entries. -/
theorem ordinaryAffine_border_bit (C : Option ι → Matrix m m R) (x : ι → m → m → σ)
    (letter : σ → ι) (hx : ∀ l i j, letter (x l i j) = l) (b : Option ι → Bool)
    (B : Matrix m n R) (U : Matrix n m R) (hs : Fintype.card n ≤ Fintype.card m) :
    let P₀ := (fromBlocks (ordinaryAffine C x) (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0).det
    let P₁ := (fromBlocks (ordinaryAffine (ordinaryBitCoeffs b C) x)
      (B.map MvPolynomial.C) (U.map MvPolynomial.C) 0).det
    P₁.support = P₀.support ∧ gaussFun (addVal ℤ k) P₀ ≤ gaussFun (addVal ℤ k) P₁ ∧
      gaussFun (addVal ℤ k) P₁ ≤ gaussFun (addVal ℤ k) P₀ +
          ((Fintype.card m - Fintype.card n : ℕ) : ℤ) := by
  dsimp only
  rw [ordinaryAffine_bit_eq C x letter hx b, det_affine_border_grade _ B U _ _ hs]
  exact affineGradeScale_gauss _ _ _ _
      (totalDegree_det_affine_border _ B U (ordinaryAffine_degree C x))

end Affine

section Normalized

/-- Subtracting the two determinant-order changes bounds the signed scalar-output change.
The bounds are unchanged after cancelling the positive common copy factor. -/
theorem normalizedScalar_bit_bound (s copies : ℕ) (hc : 0 < copies)
    {d₀ d₁ f₀ f₁ : ℤ}
    (hSquare₁ : copies * d₀ ≤ copies * d₁)
    (hSquare₂ : copies * d₁ ≤ copies * d₀ + (s : ℤ) * copies)
    (hBorder₁ : copies * (d₀ + f₀) ≤ copies * (d₁ + f₁))
    (hBorder₂ : copies * (d₁ + f₁) ≤ copies * (d₀ + f₀) + (s : ℤ) * copies) :
    |f₁ - f₀| ≤ (s : ℤ) := by
  have hc' : (0 : ℤ) < copies := by exact_mod_cast hc
  have hsq₁ := le_of_mul_le_mul_left hSquare₁ hc'
  have hsq₂ : d₁ ≤ d₀ + s := by
    apply le_of_mul_le_mul_left _ hc'
    calc
      _ ≤ copies * d₀ + (s : ℤ) * copies := hSquare₂
      _ = _ := by ring
  have hb₁ := le_of_mul_le_mul_left hBorder₁ hc'
  have hb₂ : d₁ + f₁ ≤ d₀ + f₀ + s := by
    apply le_of_mul_le_mul_left _ hc'
    calc
      _ ≤ copies * (d₀ + f₀) + (s : ℤ) * copies := hBorder₂
      _ = _ := by ring
  exact abs_le.mpr ⟨by omega, by omega⟩

end Normalized

end Counting.FixedJoin
