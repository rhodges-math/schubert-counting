module

public import SchubertCounting.Ellipsoid.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# The central-cut step of the ellipsoid method

Let `E = E(A, a)` be an ellipsoid in `ℝ^d`, `d ≥ 2`, with `A` symmetric positive definite, and
let `g` be a direction with `σ² = gᵀ A g > 0`. The half `E ∩ {x | g · x ≤ g · a}` lies in the
ellipsoid `E(A', a')` (`Ellipsoid.mem_cut`) with

* `A' = d²/(d² − 1) · (A − 2/((d + 1) σ²) · (A g)(A g)ᵀ)` (`Ellipsoid.cutMatrix`),
* `a' = a − A g / ((d + 1) σ)` (`Ellipsoid.cutCenter`).

This is the update of the central-cut ellipsoid method (Grötschel, Lovász and Schrijver,
*Geometric Algorithms and Combinatorial Optimization*, §3.2). The new matrix is rational in `A`
and `g`; only the centre needs the square root `σ`.

The determinant of `A'` is `(d²/(d² − 1))^d (d − 1)/(d + 1) det A`
(`Ellipsoid.det_cutMatrix`, by the matrix determinant lemma), and this factor is at most
`exp(−1/(d + 1))` (`Ellipsoid.cutFactor_le_exp`). The new form lies between
`(d/(d + 1))² A` and `d²/(d² − 1) A` (`Ellipsoid.form_cutMatrix_ge`,
`Ellipsoid.form_cutMatrix_le`).

## Main definitions

* `Ellipsoid.dil d`: the factor `d²/(d² − 1)`.
* `Ellipsoid.cutMatrix A g`, `Ellipsoid.cutCenter A a g`: the updated ellipsoid.

## Main results

* `Ellipsoid.mem_cut`: the half-ellipsoid lies in the updated ellipsoid.
* `Ellipsoid.det_cutMatrix`, `Ellipsoid.cutFactor_le_exp`: the determinant decreases.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d : ℕ}

/-- The dilation factor `d²/(d² − 1)` of the central-cut step in dimension `d`. -/
noncomputable def dil (d : ℕ) : ℝ := (d : ℝ) ^ 2 / ((d : ℝ) ^ 2 - 1)

/-- The matrix `d²/(d² − 1) · (A − 2/((d + 1) gᵀAg) · (A g)(A g)ᵀ)` of the ellipsoid after a
central cut in direction `g`. -/
noncomputable def cutMatrix (A : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  dil d • (A - (2 / (((d : ℝ) + 1) * form A g)) • vecMulVec (A *ᵥ g) (A *ᵥ g))

/-- The centre `a − A g / ((d + 1) √(gᵀAg))` of the ellipsoid after a central cut in direction
`g`. -/
noncomputable def cutCenter (A : Matrix (Fin d) (Fin d) ℝ) (a g : Fin d → ℝ) : Fin d → ℝ :=
  a - (1 / (((d : ℝ) + 1) * Real.sqrt (form A g))) • (A *ᵥ g)

/-- The cast of a dimension at least two. -/
theorem two_le_cast (hd : 2 ≤ d) : (2 : ℝ) ≤ d := by exact_mod_cast hd

/-- The dilation factor `d²/(d² − 1)` is positive. -/
theorem dil_pos (hd : 2 ≤ d) : 0 < dil d := by
  have h := two_le_cast hd
  unfold dil
  apply div_pos <;> nlinarith

/-- The bilinear form of the updated matrix. -/
theorem bil_cutMatrix (A : Matrix (Fin d) (Fin d) ℝ) (g u v : Fin d → ℝ) :
    bil (cutMatrix A g) u v =
      dil d * (bil A u v - 2 / (((d : ℝ) + 1) * form A g) * (bil A u g * bil A v g)) := by
  simp only [cutMatrix, bil_smul_mat, bil_sub_mat, bil_vecMulVec]
  rw [dotProduct_comm (A *ᵥ g) v]
  rfl

/-- The updated matrix of a symmetric matrix is symmetric. -/
theorem cutMatrix_transpose {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) (g : Fin d → ℝ) :
    (cutMatrix A g)ᵀ = cutMatrix A g := by
  simp [cutMatrix, transpose_smul, transpose_sub, hA]

/-- The updated form is at most `d²/(d² − 1)` times the old one. -/
theorem form_cutMatrix_le (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} {g : Fin d → ℝ}
    (hg : 0 < form A g) (u : Fin d → ℝ) : form (cutMatrix A g) u ≤ dil d * form A u := by
  have h := two_le_cast hd
  rw [form, bil_cutMatrix]
  apply mul_le_mul_of_nonneg_left _ (dil_pos hd).le
  have : 0 ≤ 2 / (((d : ℝ) + 1) * form A g) * (bil A u g * bil A u g) :=
    mul_nonneg (div_nonneg (by norm_num) (by positivity)) (mul_self_nonneg _)
  simp only [form] at this ⊢; linarith

/-- The updated form is at least `(d/(d + 1))²` times the old one. -/
theorem form_cutMatrix_ge (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    (hpos : ∀ u, 0 ≤ form A u) {g : Fin d → ℝ} (hg : 0 < form A g) (u : Fin d → ℝ) :
    ((d : ℝ) / (d + 1)) ^ 2 * form A u ≤ form (cutMatrix A g) u := by
  have h := two_le_cast hd
  have hcs := bil_sq_le hA hpos u g
  have hF := hpos u
  set F := form A u
  set G := bil A u g
  set S := form A g
  have hc : 2 / (((d : ℝ) + 1) * S) * (G * G) ≤ 2 / ((d : ℝ) + 1) * F := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 2 * (G * G) ≤ 2 * (F * S) := by nlinarith
    calc 2 * (G * G) ≤ 2 * (F * S) := this
      _ = 2 / ((d : ℝ) + 1) * F * (((d : ℝ) + 1) * S) := by field_simp
  rw [form, bil_cutMatrix]
  have hd2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  calc ((d : ℝ) / (d + 1)) ^ 2 * F = dil d * (F - 2 / ((d : ℝ) + 1) * F) := by
        unfold dil; field_simp; ring
    _ ≤ dil d * (F - 2 / (((d : ℝ) + 1) * S) * (G * G)) :=
        mul_le_mul_of_nonneg_left (by linarith) (dil_pos hd).le

/-- The updated form of a positive semidefinite form is positive semidefinite. -/
theorem form_cutMatrix_nonneg (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    (hpos : ∀ u, 0 ≤ form A u) {g : Fin d → ℝ} (hg : 0 < form A g) (u : Fin d → ℝ) :
    0 ≤ form (cutMatrix A g) u :=
  (mul_nonneg (sq_nonneg _) (hpos u)).trans (form_cutMatrix_ge hd hA hpos hg u)

/-- **The central cut.** For `d ≥ 2`, a symmetric positive semidefinite invertible `A` and a
direction `g` with `gᵀ A g > 0`, every point `x` of `E(A, a)` with `g · x ≤ g · a` lies in the
updated ellipsoid. -/
theorem mem_cut (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    (hpos : ∀ u, 0 ≤ form A u) (hdet : IsUnit A.det) {g : Fin d → ℝ} (hg : 0 < form A g)
    {a x : Fin d → ℝ} (hx : x ∈ ellipsoid A a) (hcut : g ⬝ᵥ x ≤ g ⬝ᵥ a) :
    x ∈ ellipsoid (cutMatrix A g) (cutCenter A a g) := by
  obtain ⟨w, hxw, hw⟩ := exists_mulVec_of_mem hdet hx
  have hD := two_le_cast hd
  set σ := Real.sqrt (form A g) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.mpr hg
  have hσ2 : form A g = σ ^ 2 := (Real.sq_sqrt hg.le).symm
  set s := bil A g w with hsdef
  have hs : s ≤ 0 := by
    have h1 : g ⬝ᵥ (x - a) = s := by rw [hxw]; rfl
    rw [dotProduct_sub] at h1; linarith
  have hs2 : s ^ 2 ≤ σ ^ 2 := by
    have := bil_sq_le hA hpos g w
    rw [← hσ2]; nlinarith [hpos g, hpos w]
  have hsσ : 0 ≤ s + σ := by nlinarith
  set q := form A w with hqdef
  set p := (σ + 2 * s) / (((d : ℝ) - 1) * σ ^ 2) with hpdef
  set κ := 1 / (((d : ℝ) + 1) * σ) with hκdef
  set w' := (dil d)⁻¹ • (w + p • g) with hw'def
  have hsym : bil A w g = s := bil_comm hA w g
  have hgg : bil A g g = σ ^ 2 := hσ2
  have hdil : dil d ≠ 0 := (dil_pos hd).ne'
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd2 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hσ0 : σ ≠ 0 := hσ.ne'
  -- the new form evaluated against `w'`
  have hkey : ∀ u, bil (cutMatrix A g) u w' = bil A u w + κ * bil A u g := by
    intro u
    rw [bil_cutMatrix, hσ2]
    simp only [hw'def, bil_smul_left, bil_smul_right, bil_add_left, bil_add_right, hsym, hgg]
    rw [hpdef, hκdef]
    field_simp
    ring
  have hform : form (cutMatrix A g) w' ≤ 1 := by
    have h1 := hkey w'
    rw [form, h1]
    simp only [hw'def, bil_smul_left, bil_add_left, hsym, hgg]
    have hww : bil A w w = q := rfl
    rw [hww, ← hsdef]
    have hid : q + p * s + κ * (s + p * σ ^ 2) =
        q + 2 * (s * (s + σ)) / (((d : ℝ) - 1) * σ ^ 2) + 1 / ((d : ℝ) ^ 2 - 1) := by
      rw [hpdef, hκdef]
      have : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp
      ring
    have hneg : 2 * (s * (s + σ)) / (((d : ℝ) - 1) * σ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by
        apply mul_nonneg <;> nlinarith)
    have hlt : q + p * s + κ * (s + p * σ ^ 2) ≤ dil d := by
      rw [hid]
      have : dil d = 1 + 1 / ((d : ℝ) ^ 2 - 1) := by
        unfold dil
        have : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp; ring
      rw [this]; linarith
    calc (dil d)⁻¹ * (q + p * s) + κ * ((dil d)⁻¹ * (s + p * σ ^ 2))
        = (dil d)⁻¹ * (q + p * s + κ * (s + p * σ ^ 2)) := by ring
      _ ≤ (dil d)⁻¹ * dil d := mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr (dil_pos hd).le)
      _ = 1 := inv_mul_cancel₀ hdil
  -- conclude with Cauchy–Schwarz for the new form
  have hBsym := cutMatrix_transpose hA g
  have hBpos := form_cutMatrix_nonneg hd hA hpos hg
  intro u
  have hxc : x - cutCenter A a g = (x - a) + κ • (A *ᵥ g) := by
    unfold cutCenter; rw [← hσdef, ← hκdef]; abel
  rw [hxc, dotProduct_add, dotProduct_smul, hxw, smul_eq_mul, dotProduct_mulVec_eq_bil,
    dotProduct_mulVec_eq_bil, ← hkey u]
  have hcs := bil_sq_le hBsym hBpos u w'
  have := hBpos u
  nlinarith

/-! ### The determinant -/

/-- **The determinant after a central cut**: `det A' = (d²/(d² − 1))^d (d − 1)/(d + 1) det A`. -/
theorem det_cutMatrix {A : Matrix (Fin d) (Fin d) ℝ} {g : Fin d → ℝ} (hg : form A g ≠ 0) :
    (cutMatrix A g).det = dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)) * A.det := by
  set c := 2 / (((d : ℝ) + 1) * form A g) with hc
  have hfac : A - c • vecMulVec (A *ᵥ g) (A *ᵥ g) = A * (1 + vecMulVec (-c • g) (A *ᵥ g)) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_smul, smul_vecMulVec, neg_smul,
      ← sub_eq_add_neg]
  have h1 : (1 + vecMulVec (-c • g) (A *ᵥ g)).det = 1 - c * form A g := by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
      smul_eq_mul, dotProduct_comm]
    unfold form bil; ring
  have h2 : 1 - c * form A g = ((d : ℝ) - 1) / ((d : ℝ) + 1) := by
    rw [hc]
    by_cases hd : (d : ℝ) + 1 = 0
    · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    · field_simp; ring
  unfold cutMatrix
  rw [det_smul, Fintype.card_fin, hfac, det_mul, h1, h2]
  ring

/-- The factor `(d²/(d² − 1))^d (d − 1)/(d + 1)` is at most `exp(−1/(d + 1))`. -/
theorem cutFactor_le_exp (hd : 2 ≤ d) :
    dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)) ≤ Real.exp (-(1 / ((d : ℝ) + 1))) := by
  have hD := two_le_cast hd
  have hd2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h1 : (d : ℝ) / (d + 1) ≤ Real.exp (-(1 / ((d : ℝ) + 1))) := by
    have := Real.add_one_le_exp (-(1 / ((d : ℝ) + 1)))
    have e : (d : ℝ) / (d + 1) = -(1 / ((d : ℝ) + 1)) + 1 := by field_simp; ring
    linarith
  have h2 : dil d ≤ Real.exp (1 / ((d : ℝ) ^ 2 - 1)) := by
    have := Real.add_one_le_exp (1 / ((d : ℝ) ^ 2 - 1))
    have e : dil d = 1 / ((d : ℝ) ^ 2 - 1) + 1 := by unfold dil; field_simp; ring
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  have hsplit : dil (k + 1) ^ (k + 1) * ((((k + 1 : ℕ) : ℝ) - 1) / (((k + 1 : ℕ) : ℝ) + 1)) =
      dil (k + 1) ^ k * (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
    rw [pow_succ, mul_assoc]
    congr 1
    unfold dil; push_cast
    have : ((k : ℝ) + 1) ^ 2 - 1 ≠ 0 := by push_cast at hd2; exact hd2
    have hk1 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by
      intro h0; rw [h0] at this; norm_num at this
    field_simp; ring
  rw [hsplit]
  have hpow : dil (k + 1) ^ k ≤ Real.exp (k * (1 / ((((k + 1 : ℕ) : ℝ)) ^ 2 - 1))) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (dil_pos hd).le h2 k
  have hsq : (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
      Real.exp (-(1 / (((k + 1 : ℕ) : ℝ) + 1))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  calc dil (k + 1) ^ k * (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) ^ 2
      ≤ Real.exp (k * (1 / ((((k + 1 : ℕ) : ℝ)) ^ 2 - 1))) *
          Real.exp (-(1 / (((k + 1 : ℕ) : ℝ) + 1))) ^ 2 :=
        mul_le_mul hpow hsq (by positivity) (by positivity)
    _ = Real.exp (-(1 / (((k + 1 : ℕ) : ℝ) + 1))) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        push_cast at hd2 ⊢
        have hk0 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        have hk1 : (k : ℝ) ≠ 0 := by
          intro h0; rw [h0] at hd2; norm_num at hd2
        field_simp
        ring

end Ellipsoid
