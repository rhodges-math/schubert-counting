module

public import SchubertCounting.Paper.CountingMinorCancellationDelta
public import SchubertCounting.Paper.CountingIncidencePencil
public import SchubertCounting.Paper.CountingShearsUpper

/-! # Example 6.3

In Example 5.1, `L_F = Id + x E_{21}` and `L_G = (Id + y₁E_{21})(Id + y₂E_{32})(Id + y₃E_{21})`
(indices from `0` in the code). Left multiplication by `L_F⁻¹` leaves the fourth row unchanged,
so the prescribed zero `S_{41} = 0` reads `g_{41} + (y₁ + y₃) g_{42} + y₂ y₃ g_{43} = 0`, with a
quadratic coefficient. Retaining the intermediate entries `H`, `S_{42}` gives three equations
with one parameter each, and the subsystem for `(g_{41}, g_{42}, g_{43}, H, S_{42}, S_{41})` has
an affine linear coefficient matrix whose inverse has `(3, 2)` entry `\hat{Inc}(q)_{43,42}`.

* `ex63_S41`, `ex63_S42`: the entries `S_{41}`, `S_{42}` of `L_F⁻¹ g L_G`.
* `ex63_updates`: `H = g_{41} + g_{42} y₁`, `S_{42} = g_{42} + g_{43} y₂`, `S_{41} = H + S_{42} y₃`.
* `ex63Mat`: the coefficient matrix of the subsystem; `ex63_mulVec`: its rows.
* `ex63Mat_eq_eval`: its entries are affine linear in the parameters.
* `ex63_inv_apply`: its inverse has `(3, 2)` entry `-(y₁ + y₃)/(y₂ y₃) = \hat{Inc}(q)_{43,42}`.
-/

@[expose] public section

namespace Counting.Linearize

open Matrix Incidence

variable {K : Type*} [Field K]

/-- `L_G = (Id + y₁E_{21})(Id + y₂E_{32})(Id + y₃E_{21})` written out. -/
theorem ex63_LG (y₁ y₂ y₃ : K) :
    shear (1 : Fin 4) 0 y₁ * shear 2 1 y₂ * shear 1 0 y₃ =
      !![1, 0, 0, 0; y₁ + y₃, 1, 0, 0; y₂ * y₃, y₂, 1, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Matrix.single_apply]

/-- The inverse of `L_F = Id + x E_{21}`. -/
theorem ex63_LF_inv (x : K) : Ring.inverse (shear (1 : Fin 4) 0 x) = shear 1 0 (-x) := by
  have h : (1 : Fin 4) ≠ 0 := by decide
  let U : (Matrix (Fin 4) (Fin 4) K)ˣ := ⟨shear 1 0 x, shear 1 0 (-x),
    by rw [shear_mul_shear h, add_neg_cancel, shear_zero],
    by rw [shear_mul_shear h, neg_add_cancel, shear_zero]⟩
  exact Ring.inverse_unit U

/-- The matrix `S = L_F⁻¹ g L_G` of Example 6.3. -/
noncomputable def ex63S (x y₁ y₂ y₃ : K) (g : Matrix (Fin 4) (Fin 4) K) :
    Matrix (Fin 4) (Fin 4) K :=
  Ring.inverse (shear (1 : Fin 4) 0 x) * g * (shear 1 0 y₁ * shear 2 1 y₂ * shear 1 0 y₃)

/-- The fourth row of `L_F⁻¹ g`, multiplied by `L_G`. -/
private theorem ex63_row (x y₁ y₂ y₃ : K) (g : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    ex63S x y₁ y₂ y₃ g 3 j = ∑ k, g 3 k *
          (!![1, 0, 0, 0; y₁ + y₃, 1, 0, 0; y₂ * y₃, y₂, 1, 0; 0, 0, 0, 1] :
            Matrix (Fin 4) (Fin 4) K) k j := by
  rw [ex63S, ex63_LG, ex63_LF_inv, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp [shear, Matrix.mul_apply, Matrix.one_apply]

/-- **The prescribed zero `S_{41}`** has the quadratic coefficient `y₂ y₃`:
`S_{41} = g_{41} + (y₁ + y₃) g_{42} + y₂ y₃ g_{43}`. -/
theorem ex63_S41 (x y₁ y₂ y₃ : K) (g : Matrix (Fin 4) (Fin 4) K) :
    ex63S x y₁ y₂ y₃ g 3 0 = g 3 0 + (y₁ + y₃) * g 3 1 + y₂ * y₃ * g 3 2 := by
  rw [ex63_row]
  simp [Fin.sum_univ_succ]
  ring

/-- The entry `S_{42} = g_{42} + g_{43} y₂`. -/
theorem ex63_S42 (x y₁ y₂ y₃ : K) (g : Matrix (Fin 4) (Fin 4) K) :
    ex63S x y₁ y₂ y₃ g 3 1 = g 3 1 + g 3 2 * y₂ := by
  rw [ex63_row]
  simp [Fin.sum_univ_succ]

/-- **The intermediate entries.** With `H = g_{41} + g_{42} y₁` and `S_{42} = g_{42} + g_{43} y₂`,
the final entry is `S_{41} = H + S_{42} y₃`; each equation involves one parameter. -/
theorem ex63_updates (x y₁ y₂ y₃ : K) (g : Matrix (Fin 4) (Fin 4) K) :
    ex63S x y₁ y₂ y₃ g 3 1 = g 3 1 + g 3 2 * y₂ ∧
      ex63S x y₁ y₂ y₃ g 3 0 = (g 3 0 + g 3 1 * y₁) + (g 3 1 + g 3 2 * y₂) * y₃ := by
  refine ⟨ex63_S42 x y₁ y₂ y₃ g, ?_⟩
  rw [ex63_S41]
  ring

/-- **The coefficient matrix of the subsystem** of Example 6.3, with rows the equations
`g_{41} = T_{41}`, `g_{42} = T_{42}`, the three updates and `S_{41} = 0`, and columns the unknowns
`(g_{41}, g_{42}, g_{43}, H, S_{42}, S_{41})`. -/
def ex63Mat (y₁ y₂ y₃ : K) : Matrix (Fin 6) (Fin 6) K :=
  !![1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    -1, -y₁, 0, 1, 0, 0;
    0, -1, -y₂, 0, 1, 0;
    0, 0, 0, -1, -y₃, 1;
    0, 0, 0, 0, 0, 1]

/-- The rows of the subsystem: `g_{41}`, `g_{42}`, `H - g_{41} - y₁ g_{42}`,
`S_{42} - g_{42} - y₂ g_{43}`, `S_{41} - H - y₃ S_{42}` and `S_{41}`. -/
theorem ex63_mulVec (y₁ y₂ y₃ g₄₁ g₄₂ g₄₃ H S₄₂ S₄₁ : K) :
    ex63Mat y₁ y₂ y₃ *ᵥ ![g₄₁, g₄₂, g₄₃, H, S₄₂, S₄₁] =
      ![g₄₁, g₄₂, H - g₄₁ - y₁ * g₄₂, S₄₂ - g₄₂ - y₂ * g₄₃, S₄₁ - H - y₃ * S₄₂, S₄₁] := by
  ext i
  fin_cases i <;> simp [ex63Mat, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The constant and linear parts of the coefficient matrix. -/
def ex63Coeffs : Option (Fin 3) → Matrix (Fin 6) (Fin 6) ℤ
  | none => !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; -1, 0, 0, 1, 0, 0; 0, -1, 0, 0, 1, 0;
      0, 0, 0, -1, 0, 1; 0, 0, 0, 0, 0, 1]
  | some 0 => !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
  | some 1 => !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0;
      0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
  | some 2 => !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0]

/-- **Every entry of the coefficient matrix is affine linear in the parameters**: it is the
evaluation of an affine linear pencil over `ℤ` at `(y₁, y₂, y₃)`. -/
theorem ex63Mat_eq_eval (y₁ y₂ y₃ : K) :
    ex63Mat y₁ y₂ y₃ = evalOverRing (Int.castRingHom K) ex63Coeffs ![y₁, y₂, y₃] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex63Mat, ex63Coeffs, evalOverRing, Fin.sum_univ_succ]

/-- The inverse of the coefficient matrix, with rows the unknowns. -/
def ex63Inv (y₁ y₂ y₃ : K) : Matrix (Fin 6) (Fin 6) K :=
  !![1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    -1 / (y₂ * y₃), -(y₁ + y₃) / (y₂ * y₃), -1 / (y₂ * y₃), -1 / y₂, -1 / (y₂ * y₃),
      1 / (y₂ * y₃);
    1, y₁, 1, 0, 0, 0;
    -1 / y₃, -y₁ / y₃, -1 / y₃, 0, -1 / y₃, 1 / y₃;
    0, 0, 0, 0, 0, 1]

/-- `ex63Inv` is a right inverse of the coefficient matrix. -/
theorem ex63Mat_mul_inv {y₁ y₂ y₃ : K} (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0) :
    ex63Mat y₁ y₂ y₃ * ex63Inv y₁ y₂ y₃ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex63Mat, ex63Inv, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring

/-- **The `(3, 2)` entry of the inverse** of the coefficient matrix is the coefficient of
`T_{42}` in `g_{43}`, namely `\hat{Inc}(q)_{43,42} = -(y₁ + y₃)/(y₂ y₃)` of Example 5.1. -/
theorem ex63_inv_apply {x y₁ y₂ y₃ : K} (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0) :
    (ex63Mat y₁ y₂ y₃)⁻¹ 2 1 = -(y₁ + y₃) / (y₂ * y₃) ∧
      (ex63Mat y₁ y₂ y₃)⁻¹ 2 1 =
        (paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃] *
          ((paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]).submatrix
            (anchorRows ex2Z ex2ExampleLabel) id)⁻¹) ex2Pos43 ex2Col43 := by
  have hinv : (ex63Mat y₁ y₂ y₃)⁻¹ = ex63Inv y₁ y₂ y₃ :=
    Matrix.inv_eq_right_inv (ex63Mat_mul_inv h₂ h₃)
  have h1 : (ex63Mat y₁ y₂ y₃)⁻¹ 2 1 = -(y₁ + y₃) / (y₂ * y₃) := by
    rw [hinv]
    rfl
  obtain ⟨-, -, -, h4, h5, -⟩ := ex2_coeff_43 (x := x) h₁ h₂ h₃
  exact ⟨h1, h1.trans (h4.trans h5).symm⟩

end Counting.Linearize
