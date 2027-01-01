module

public import SchubertCounting.Ellipsoid.Basic
public import SchubertCounting.LinearProgramming.Matrix.HadamardBound
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Data.Multiset.Fintype

/-!
# Rounding the ellipsoid

The central-cut step needs a square root, and its exact iterates have growing denominators, so
the ellipsoid method rounds every iterate (Grötschel, Lovász and Schrijver, *Geometric Algorithms
and Combinatorial Optimization*, §3.2). This file gives the three estimates behind that.

Let `B` be symmetric with `λ ‖u‖² ≤ uᵀ B u` for all `u`, `λ > 0`, and let `Δ` have entries at most
`ε` in absolute value.

* The form of `Δ` is at most `d ε ‖u‖²` (`Ellipsoid.abs_form_le_of_entry`), so
  `B + Δ` dominates `(1 − d ε/λ) B` (`Ellipsoid.form_add_ge`).
* `det (B + Δ) ≤ det B (1 + √d ε/λ)^d` (`Ellipsoid.det_add_le`): write
  `B + Δ = B (1 + B⁻¹ Δ)` and apply Hadamard's inequality to the columns of `1 + B⁻¹ Δ`, which
  have length at most `1 + √d ε/λ` (`Ellipsoid.dotProduct_le_of_mulVec_eq`).
* A centre moved by `t` with `‖t‖² ≤ δ² λ` stays inside an ellipsoid blown up by `(1 + δ)²`
  (`Ellipsoid.mem_ellipsoid_of_round`).

## Main results

* `Ellipsoid.form_add_ge`, `Ellipsoid.det_add_le`, `Ellipsoid.mem_ellipsoid_of_round`.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d : ℕ}

/-- The square norm is nonnegative. -/
theorem dotProduct_self_nonneg' (u : Fin d → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- Cauchy–Schwarz for the dot product. -/
theorem sq_dotProduct_le (u v : Fin d → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h := bil_sq_le (A := (1 : Matrix (Fin d) (Fin d) ℝ)) transpose_one
    (fun w => by simp only [form, bil_one]; exact dotProduct_self_nonneg' w) u v
  simpa only [form, bil_one] using h

/-- A matrix with entries at most `ε` has form at most `d ε ‖u‖²`. -/
theorem abs_form_le_of_entry {Δ : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ} (hΔ : ∀ i j, |Δ i j| ≤ ε)
    (u : Fin d → ℝ) : |form Δ u| ≤ d * ε * (u ⬝ᵥ u) := by
  have hε : 0 ≤ ε ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (hΔ ⟨0, h⟩ ⟨0, h⟩))
  rcases hε with hε | rfl
  swap
  · simp [form, bil, dotProduct]
  have h1 : |form Δ u| ≤ ε * (∑ i, |u i|) ^ 2 := by
    simp only [form, bil, dotProduct, mulVec]
    calc |∑ i, u i * ∑ j, Δ i j * u j| ≤ ∑ i, |u i| * ∑ j, |Δ i j| * |u j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (abs_nonneg _)
          exact le_of_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _)
      _ ≤ ∑ i, |u i| * ∑ j, ε * |u j| := by
          gcongr with i _ j _
          exact hΔ i j
      _ = ε * (∑ i, |u i|) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have h2 : (∑ i, |u i|) ^ 2 ≤ d * (u ⬝ᵥ u) := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |u i|)
    simpa [sq_abs, dotProduct, sq, Finset.card_univ] using this
  calc |form Δ u| ≤ ε * (∑ i, |u i|) ^ 2 := h1
    _ ≤ ε * (d * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left h2 hε
    _ = d * ε * (u ⬝ᵥ u) := by ring

/-- `B + Δ` dominates `(1 − d ε/λ) B` when `B` dominates `λ` times the identity. -/
theorem form_add_ge {B Δ : Matrix (Fin d) (Fin d) ℝ} {lam ε : ℝ} (hlam : 0 < lam)
    (hB : ∀ u, lam * (u ⬝ᵥ u) ≤ form B u) (hΔ : ∀ i j, |Δ i j| ≤ ε) (u : Fin d → ℝ) :
    (1 - d * ε / lam) * form B u ≤ form (B + Δ) u := by
  have h1 := abs_form_le_of_entry hΔ u
  have h2 := hB u
  have hd0 : 0 ≤ (d : ℝ) * ε := by
    have := (abs_nonneg _).trans h1
    rcases (dotProduct_self_nonneg' u).eq_or_lt with h | h
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · simp [hd]
      · exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hΔ ⟨0, hd⟩ ⟨0, hd⟩))
    · exact nonneg_of_mul_nonneg_left this h
  have h3 : d * ε / lam * form B u ≥ d * ε * (u ⬝ᵥ u) := by
    rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hlam]
    nlinarith
  simp only [form, bil_add_mat] at h1 h3 ⊢
  have := neg_abs_le (bil Δ u u)
  nlinarith

/-- If `λ ‖u‖² ≤ uᵀ B u` and `B w = v`, then `‖w‖² ≤ ‖v‖²/λ²`. -/
theorem dotProduct_le_of_mulVec_eq {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hB : ∀ u, lam * (u ⬝ᵥ u) ≤ form B u) {v w : Fin d → ℝ} (hw : B *ᵥ w = v) :
    w ⬝ᵥ w ≤ (v ⬝ᵥ v) / lam ^ 2 := by
  have h1 := hB w
  have h1' : form B w = w ⬝ᵥ v := by rw [form, bil, hw]
  rw [h1'] at h1
  have h2 := sq_dotProduct_le w v
  have hw0 := dotProduct_self_nonneg' w
  rw [le_div_iff₀ (by positivity)]
  rcases hw0.eq_or_lt with h | h
  · rw [← h]; simp [dotProduct_self_nonneg']
  · have : (lam * (w ⬝ᵥ w)) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) :=
      (pow_le_pow_left₀ (by positivity) h1 2).trans h2
    nlinarith

/-- A form that dominates a positive multiple of the identity has an invertible matrix. -/
theorem isUnit_det_of_form_ge {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hB : ∀ u, lam * (u ⬝ᵥ u) ≤ form B u) : IsUnit B.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : B *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  have := dotProduct_le_of_mulVec_eq hlam hB h0
  simp only [dotProduct_zero, zero_div] at this
  have h := le_antisymm this (dotProduct_self_nonneg' _)
  have : x - y = 0 := by
    ext i
    have hi : (x - y) i * (x - y) i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((x - y) j))).mp h
        i (Finset.mem_univ _)
      exact this
    simpa using mul_self_eq_zero.mp hi
  exact sub_eq_zero.mp this

/-- A symmetric form that dominates a positive multiple of the identity is positive definite. -/
theorem posDef_of_form_ge {B : Matrix (Fin d) (Fin d) ℝ} (hBs : Bᵀ = B) {lam : ℝ}
    (hlam : 0 < lam) (hB : ∀ u, lam * (u ⬝ᵥ u) ≤ form B u) : B.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hBs], fun x hx => ?_⟩
  have hx' : 0 < x ⬝ᵥ x := by
    rcases (dotProduct_self_nonneg' x).eq_or_lt with h | h
    · exfalso; apply hx
      ext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp h.symm
        i (Finset.mem_univ _)
      simpa using mul_self_eq_zero.mp this
    · exact h
  have := hB x
  simp only [star_trivial]
  exact lt_of_lt_of_le (mul_pos hlam hx') this

/-- The Euclidean length of a column, as a square root of a dot product. -/
theorem norm_toLp_eq (f : Fin d → ℝ) : ‖WithLp.toLp 2 f‖ = Real.sqrt (f ⬝ᵥ f) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- **The determinant of a perturbed form.** If `B` is symmetric with `λ ‖u‖² ≤ uᵀ B u` and the
entries of `Δ` are at most `ε`, then `det (B + Δ) ≤ det B (1 + √d ε/λ)^d`. -/
theorem det_add_le {B Δ : Matrix (Fin d) (Fin d) ℝ} {lam ε : ℝ} (hBs : Bᵀ = B) (hlam : 0 < lam)
    (hε : 0 ≤ ε) (hB : ∀ u, lam * (u ⬝ᵥ u) ≤ form B u) (hΔ : ∀ i j, |Δ i j| ≤ ε) :
    (B + Δ).det ≤ B.det * (1 + Real.sqrt d * ε / lam) ^ d := by
  have hU := isUnit_det_of_form_ge hlam hB
  have hpos := (posDef_of_form_ge hBs hlam hB).det_pos
  set X := B⁻¹ * Δ
  have hfac : B + Δ = B * (1 + X) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hU,
      Matrix.one_mul]
  have hcol : ∀ j, ‖WithLp.toLp 2 (fun i => (1 + X) i j)‖ ≤ 1 + Real.sqrt d * ε / lam := by
    intro j
    set c : Fin d → ℝ := fun i => X i j
    set v : Fin d → ℝ := fun i => Δ i j
    have hcv : B *ᵥ c = v := by
      ext i
      have : (B * X) i j = Δ i j := by
        rw [← Matrix.mul_assoc, mul_nonsing_inv _ hU, Matrix.one_mul]
      show (B *ᵥ c) i = Δ i j
      rw [← this, Matrix.mul_apply]; rfl
    have hv : v ⬝ᵥ v ≤ d * ε ^ 2 := by
      calc v ⬝ᵥ v = ∑ i, Δ i j * Δ i j := rfl
        _ ≤ ∑ _i : Fin d, ε ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ i j) 2
        _ = d * ε ^ 2 := by simp
    have hc : c ⬝ᵥ c ≤ (Real.sqrt d * ε / lam) ^ 2 := by
      refine (dotProduct_le_of_mulVec_eq hlam hB hcv).trans ?_
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right hv (by positivity)
    set r := Real.sqrt d * ε / lam
    have hr : 0 ≤ r := by positivity
    have hcr : Real.sqrt (c ⬝ᵥ c) ≤ r := Real.sqrt_le_iff.mpr ⟨hr, hc⟩
    have hcj : c j ≤ r := by
      have : c j * c j ≤ c ⬝ᵥ c :=
        Finset.single_le_sum (f := fun i => c i * c i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ j)
      nlinarith [this, hc]
    rw [norm_toLp_eq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hexp : (fun i => (1 + X) i j) ⬝ᵥ (fun i => (1 + X) i j) = 1 + 2 * c j + c ⬝ᵥ c := by
      simp only [dotProduct, Matrix.add_apply, Matrix.one_apply, c]
      simp only [add_mul, mul_add, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', ite_mul, mul_ite]
      ring
    rw [hexp]
    nlinarith
  have hdet : |(1 + X).det| ≤ (1 + Real.sqrt d * ε / lam) ^ d := by
    refine (LinearProgramming.abs_det_le_prod_column_norm _).trans ?_
    calc ∏ j : Fin d, ‖WithLp.toLp 2 (fun i => (1 + X) i j)‖
        ≤ ∏ _j : Fin d, (1 + Real.sqrt d * ε / lam) := by
          gcongr with j
          exact hcol j
      _ = _ := by simp
  rw [hfac, det_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdet) hpos.le

/-- **Rounding the centre.** If `μ uᵀ A u ≤ uᵀ B u`, `λ ‖u‖² ≤ uᵀ A u`, the centre moves by `t`
with `‖t‖² ≤ δ² λ`, and `(1 + δ)² ≤ μ`, then `E(A, a) ⊆ E(B, a + t)`. -/
theorem mem_ellipsoid_of_round {A B : Matrix (Fin d) (Fin d) ℝ} {lam μ δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : (1 + δ) ^ 2 ≤ μ) (hA : ∀ u, lam * (u ⬝ᵥ u) ≤ form A u)
    (hB : ∀ u, μ * form A u ≤ form B u) {a t x : Fin d → ℝ} (ht : t ⬝ᵥ t ≤ δ ^ 2 * lam)
    (hx : x ∈ ellipsoid A a) : x ∈ ellipsoid B (a + t) := by
  refine mem_ellipsoid_of_shift hδ hμ hB (fun u => ?_) hx
  calc (u ⬝ᵥ t) ^ 2 ≤ (u ⬝ᵥ u) * (t ⬝ᵥ t) := sq_dotProduct_le u t
    _ ≤ (u ⬝ᵥ u) * (δ ^ 2 * lam) := mul_le_mul_of_nonneg_left ht (dotProduct_self_nonneg' u)
    _ = δ ^ 2 * (lam * (u ⬝ᵥ u)) := by ring
    _ ≤ δ ^ 2 * form A u := mul_le_mul_of_nonneg_left (hA u) (sq_nonneg _)

end Ellipsoid
