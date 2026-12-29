import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Ellipsoids of positive semidefinite forms

For a real square matrix `A` and a point `a`, the ellipsoid `E(A, a)` is the set of points `x`
with `(u · (x − a))² ≤ uᵀ A u` for every direction `u` (`Ellipsoid.ellipsoid`). For a positive
definite symmetric `A` this is the usual ellipsoid `{x | (x − a)ᵀ A⁻¹ (x − a) ≤ 1}`, and every
point `x` of it has `x − a = A w` with `wᵀ A w ≤ 1` (`Ellipsoid.exists_mulVec_of_mem`). The
description by support functions needs no inverse, and it is monotone in the form: if
`uᵀ A u ≤ uᵀ B u` for all `u`, then `E(A, a) ⊆ E(B, a)`.

The basic tool is the Cauchy–Schwarz inequality `(uᵀ A v)² ≤ (uᵀ A u)(vᵀ A v)` for a symmetric
positive semidefinite form (`Ellipsoid.bil_sq_le`).

## Main definitions

* `Ellipsoid.bil A u v`: the bilinear form `uᵀ A v`.
* `Ellipsoid.form A u`: the quadratic form `uᵀ A u`.
* `Ellipsoid.FormLe A B`: `uᵀ A u ≤ uᵀ B u` for all `u`.
* `Ellipsoid.ellipsoid A a`: the ellipsoid of `A` centred at `a`.

## Main results

* `Ellipsoid.bil_sq_le`: Cauchy–Schwarz for symmetric positive semidefinite forms.
* `Ellipsoid.exists_mulVec_of_mem`: the primal description of the points of an ellipsoid.
* `Ellipsoid.mem_ellipsoid_of_shift`: a blown-up ellipsoid with a displaced centre contains the
  original one.
* `Ellipsoid.mem_ellipsoid_smul_one`: a ball lies in the ellipsoid of a multiple of the identity.
-/

namespace Ellipsoid

open Matrix

variable {n : Type*} [Fintype n]

/-- The bilinear form `uᵀ A v` of a square real matrix `A`. -/
def bil (A : Matrix n n ℝ) (u v : n → ℝ) : ℝ := u ⬝ᵥ A *ᵥ v

/-- The quadratic form `uᵀ A u` of a square real matrix `A`. -/
def form (A : Matrix n n ℝ) (u : n → ℝ) : ℝ := bil A u u

/-- The order of quadratic forms: `uᵀ A u ≤ uᵀ B u` for every `u`. -/
def FormLe (A B : Matrix n n ℝ) : Prop := ∀ u, form A u ≤ form B u

/-- The ellipsoid of the form `A` centred at `a`: the points `x` with `(u · (x − a))² ≤ uᵀ A u`
for every `u`. -/
def ellipsoid (A : Matrix n n ℝ) (a : n → ℝ) : Set (n → ℝ) :=
  {x | ∀ u, (u ⬝ᵥ (x - a)) ^ 2 ≤ form A u}

/-! ### Bilinear algebra -/

/-- The bilinear form is additive in its left argument. -/
theorem bil_add_left (A : Matrix n n ℝ) (u u' v : n → ℝ) :
    bil A (u + u') v = bil A u v + bil A u' v := by
  simp [bil, add_dotProduct]

/-- The bilinear form is additive in its right argument. -/
theorem bil_add_right (A : Matrix n n ℝ) (u v v' : n → ℝ) :
    bil A u (v + v') = bil A u v + bil A u v' := by
  simp [bil, mulVec_add, dotProduct_add]

/-- The bilinear form is homogeneous in its left argument. -/
theorem bil_smul_left (A : Matrix n n ℝ) (c : ℝ) (u v : n → ℝ) :
    bil A (c • u) v = c * bil A u v := by
  simp [bil, smul_dotProduct]

/-- The bilinear form is homogeneous in its right argument. -/
theorem bil_smul_right (A : Matrix n n ℝ) (c : ℝ) (u v : n → ℝ) :
    bil A u (c • v) = c * bil A u v := by
  simp [bil, mulVec_smul, dotProduct_smul]

/-- The bilinear form respects differences in its left argument. -/
theorem bil_sub_left (A : Matrix n n ℝ) (u u' v : n → ℝ) :
    bil A (u - u') v = bil A u v - bil A u' v := by
  simp [bil, sub_dotProduct]

/-- The bilinear form respects differences in its right argument. -/
theorem bil_sub_right (A : Matrix n n ℝ) (u v v' : n → ℝ) :
    bil A u (v - v') = bil A u v - bil A u v' := by
  simp [bil, mulVec_sub, dotProduct_sub]

/-- A symmetric form is symmetric in its two arguments. -/
theorem bil_comm {A : Matrix n n ℝ} (hA : Aᵀ = A) (u v : n → ℝ) : bil A u v = bil A v u := by
  unfold bil
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

/-- The bilinear form of a sum of matrices. -/
theorem bil_add_mat (A B : Matrix n n ℝ) (u v : n → ℝ) :
    bil (A + B) u v = bil A u v + bil B u v := by
  simp [bil, add_mulVec, dotProduct_add]

/-- The bilinear form of a difference of matrices. -/
theorem bil_sub_mat (A B : Matrix n n ℝ) (u v : n → ℝ) :
    bil (A - B) u v = bil A u v - bil B u v := by
  simp [bil, sub_mulVec, dotProduct_sub]

/-- The bilinear form of a multiple of a matrix. -/
theorem bil_smul_mat (c : ℝ) (A : Matrix n n ℝ) (u v : n → ℝ) :
    bil (c • A) u v = c * bil A u v := by
  simp [bil, smul_mulVec, dotProduct_smul]

/-- The form of a rank-one matrix `x yᵀ` is `(u · x)(y · v)`. -/
theorem bil_vecMulVec (x y u v : n → ℝ) :
    bil (vecMulVec x y) u v = (u ⬝ᵥ x) * (y ⬝ᵥ v) := by
  simp [bil, vecMulVec_mulVec, dotProduct_smul]; ring

/-- `u · (A v)` is the bilinear form. -/
theorem dotProduct_mulVec_eq_bil (A : Matrix n n ℝ) (u v : n → ℝ) : u ⬝ᵥ A *ᵥ v = bil A u v :=
  rfl

/-- The bilinear form of the identity is the dot product. -/
theorem bil_one (u v : n → ℝ) [DecidableEq n] : bil (1 : Matrix n n ℝ) u v = u ⬝ᵥ v := by
  simp [bil]

/-! ### Cauchy–Schwarz -/

/-- **Cauchy–Schwarz** for a symmetric positive semidefinite form. -/
theorem bil_sq_le {A : Matrix n n ℝ} (hA : Aᵀ = A) (hpos : ∀ u, 0 ≤ form A u) (u v : n → ℝ) :
    bil A u v ^ 2 ≤ form A u * form A v := by
  have h : ∀ t : ℝ, 0 ≤ form A v * (t * t) + 2 * bil A u v * t + form A u := by
    intro t
    have := hpos (u + t • v)
    simp only [form, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
      bil_comm hA v u] at this ⊢
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

/-! ### The primal description -/

/-- A point of the ellipsoid of an invertible form is `a + A w` with `wᵀ A w ≤ 1`. -/
theorem exists_mulVec_of_mem [DecidableEq n] {A : Matrix n n ℝ} (hdet : IsUnit A.det)
    {a x : n → ℝ} (hx : x ∈ ellipsoid A a) : ∃ w, x - a = A *ᵥ w ∧ form A w ≤ 1 := by
  refine ⟨A⁻¹ *ᵥ (x - a), ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · have h := hx (A⁻¹ *ᵥ (x - a))
    have he : form A (A⁻¹ *ᵥ (x - a)) = A⁻¹ *ᵥ (x - a) ⬝ᵥ (x - a) := by
      rw [form, bil, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    rw [he] at h ⊢
    nlinarith

/-- Every point of an ellipsoid bounds the form: `(u · (x − a))² ≤ uᵀ A u` gives `0 ≤ uᵀ A u`. -/
theorem form_nonneg_of_mem {A : Matrix n n ℝ} {a x : n → ℝ} (hx : x ∈ ellipsoid A a)
    (u : n → ℝ) : 0 ≤ form A u :=
  (sq_nonneg _).trans (hx u)

/-! ### Comparison of ellipsoids -/

/-- **Blowing up absorbs a displaced centre.** If `μ uᵀ A u ≤ uᵀ B u`, the displacement `d`
satisfies `(u · d)² ≤ δ² uᵀ A u`, and `(1 + δ)² ≤ μ`, then `E(A, a) ⊆ E(B, a + d)`. -/
theorem mem_ellipsoid_of_shift {A B : Matrix n n ℝ} {μ δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : (1 + δ) ^ 2 ≤ μ) (hB : ∀ u, μ * form A u ≤ form B u) {a d x : n → ℝ}
    (hd : ∀ u, (u ⬝ᵥ d) ^ 2 ≤ δ ^ 2 * form A u) (hx : x ∈ ellipsoid A a) :
    x ∈ ellipsoid B (a + d) := by
  intro u
  have hF := form_nonneg_of_mem hx u
  have hp := hx u
  have hq := hd u
  have hxd : u ⬝ᵥ (x - (a + d)) = u ⬝ᵥ (x - a) - u ⬝ᵥ d := by
    rw [← dotProduct_sub]; congr 1; abel
  rw [hxd]
  set p := u ⬝ᵥ (x - a)
  set q := u ⬝ᵥ d
  set F := form A u
  have hpq : |p| * |q| ≤ δ * F := by
    rw [← abs_mul]
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc (p * q) ^ 2 = p ^ 2 * q ^ 2 := by ring
      _ ≤ F * (δ ^ 2 * F) := mul_le_mul hp hq (sq_nonneg _) hF
      _ = (δ * F) ^ 2 := by ring
  have hpq' : -(p * q) ≤ δ * F := by
    have := neg_abs_le (p * q); rw [abs_mul] at this; linarith
  calc (p - q) ^ 2 = p ^ 2 - 2 * (p * q) + q ^ 2 := by ring
    _ ≤ F + 2 * (δ * F) + δ ^ 2 * F := by linarith
    _ = (1 + δ) ^ 2 * F := by ring
    _ ≤ μ * F := mul_le_mul_of_nonneg_right hμ hF
    _ ≤ form B u := hB u

/-- A ball of squared radius `r` about `a` lies in the ellipsoid of `r • 1`. -/
theorem mem_ellipsoid_smul_one [DecidableEq n] {r : ℝ} {a x : n → ℝ}
    (hx : (x - a) ⬝ᵥ (x - a) ≤ r) : x ∈ ellipsoid (r • (1 : Matrix n n ℝ)) a := by
  intro u
  have hsymm : (1 : Matrix n n ℝ)ᵀ = 1 := transpose_one
  have hself : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ v := fun v =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hpos : ∀ v, 0 ≤ form (1 : Matrix n n ℝ) v := fun v => by
    simp only [form, bil_one]; exact hself v
  have h := bil_sq_le hsymm hpos u (x - a)
  simp only [form, bil_one, bil_smul_mat] at h ⊢
  have hu : 0 ≤ u ⬝ᵥ u := hself u
  nlinarith [mul_le_mul_of_nonneg_left hx hu]

end Ellipsoid
