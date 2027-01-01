module

public import SchubertCounting.Ellipsoid.CentralCut
public import SchubertCounting.Ellipsoid.Rounding

/-!
# One rounded step of the ellipsoid method

Let `A` be symmetric with `λ ‖u‖² ≤ uᵀ A u`, `λ > 0`, and let `g ≠ 0`. The exact central cut gives
`A* = cutMatrix A g` and `a* = cutCenter A a g`, with `λ* ‖u‖² ≤ uᵀ A* u` for
`λ* = (d/(d + 1))² λ`. The rounded step replaces them by

* `A' = μ A* + Δ`, where `μ ≥ 1` is a blow-up factor and the symmetric error `Δ` has entries at
  most `ε`;
* `a' = a* + t`, where `‖t‖² ≤ δ² λ*`.

If `(1 + δ)² ≤ μ − d ε/λ*`, then (`Ellipsoid.roundStep`):

* the half `E(A, a) ∩ {x | g · x ≤ g · a}` lies in `E(A', a')`;
* `A'` is symmetric and `λ* ‖u‖² ≤ uᵀ A' u`;
* `uᵀ A' u ≤ (μ + d ε/λ*) · d²/(d² − 1) · uᵀ A u`;
* `det A' ≤ μ^d (1 + √d ε/(μ λ*))^d · (d²/(d² − 1))^d (d − 1)/(d + 1) · det A`.

These are the invariants of the rounded central-cut method (Grötschel, Lovász and Schrijver,
*Geometric Algorithms and Combinatorial Optimization*, §3.2).

## Main results

* `Ellipsoid.roundStep`: the four properties of the rounded step.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d : ℕ}

/-- A form dominating a positive multiple of the identity is positive at nonzero vectors. -/
theorem form_pos_of_ge {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ u, lam * (u ⬝ᵥ u) ≤ form A u) {g : Fin d → ℝ} (hg : g ≠ 0) : 0 < form A g := by
  have hgg : 0 < g ⬝ᵥ g := by
    rcases (dotProduct_self_nonneg' g).eq_or_lt with h | h
    · exfalso; apply hg
      ext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (g j))).mp h.symm
        i (Finset.mem_univ _)
      simpa using mul_self_eq_zero.mp this
    · exact h
  exact lt_of_lt_of_le (mul_pos hlam hgg) (hA g)

/-- The form of the exact cut dominates `(d/(d + 1))² λ` times the identity. -/
theorem cutMatrix_ge_lam (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ} (hAs : Aᵀ = A) {lam : ℝ}
    (hlam : 0 < lam) (hA : ∀ u, lam * (u ⬝ᵥ u) ≤ form A u) {g : Fin d → ℝ} (hg : g ≠ 0)
    (u : Fin d → ℝ) : ((d : ℝ) / (d + 1)) ^ 2 * lam * (u ⬝ᵥ u) ≤ form (cutMatrix A g) u := by
  have hpos : ∀ u, 0 ≤ form A u := fun u =>
    (mul_nonneg hlam.le (dotProduct_self_nonneg' u)).trans (hA u)
  have h := form_cutMatrix_ge hd hAs hpos (form_pos_of_ge hlam hA hg) u
  calc ((d : ℝ) / (d + 1)) ^ 2 * lam * (u ⬝ᵥ u) = ((d : ℝ) / (d + 1)) ^ 2 * (lam * (u ⬝ᵥ u)) := by
        ring
    _ ≤ ((d : ℝ) / (d + 1)) ^ 2 * form A u := mul_le_mul_of_nonneg_left (hA u) (sq_nonneg _)
    _ ≤ _ := h

/-- **The rounded step.** With `λ* = (d/(d + 1))² λ`, `A' = μ A* + Δ` and `a' = a* + t`, under
`(1 + δ)² ≤ μ − d ε/λ*`: the half-ellipsoid lies in `E(A', a')`, `A'` is symmetric and dominates
`λ*`, its form is at most `(μ + d ε/λ*) d²/(d² − 1)` times the old one, and its determinant
shrinks by the stated factor. -/
theorem roundStep (hd : 2 ≤ d) {A Δ : Matrix (Fin d) (Fin d) ℝ} (hAs : Aᵀ = A) {lam μ ε δ : ℝ}
    (hlam : 0 < lam) (hA : ∀ u, lam * (u ⬝ᵥ u) ≤ form A u) {g a t : Fin d → ℝ} (hg : g ≠ 0)
    (hμ : 1 ≤ μ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hΔs : Δᵀ = Δ) (hΔ : ∀ i j, |Δ i j| ≤ ε)
    (ht : t ⬝ᵥ t ≤ δ ^ 2 * (((d : ℝ) / (d + 1)) ^ 2 * lam))
    (hround : (1 + δ) ^ 2 ≤ μ - d * ε / (((d : ℝ) / (d + 1)) ^ 2 * lam)) :
    (∀ x ∈ ellipsoid A a, g ⬝ᵥ x ≤ g ⬝ᵥ a →
        x ∈ ellipsoid (μ • cutMatrix A g + Δ) (cutCenter A a g + t)) ∧
      (μ • cutMatrix A g + Δ)ᵀ = μ • cutMatrix A g + Δ ∧
      (∀ u, ((d : ℝ) / (d + 1)) ^ 2 * lam * (u ⬝ᵥ u) ≤ form (μ • cutMatrix A g + Δ) u) ∧
      (∀ u, form (μ • cutMatrix A g + Δ) u ≤
        (μ + d * ε / (((d : ℝ) / (d + 1)) ^ 2 * lam)) * dil d * form A u) ∧
      (μ • cutMatrix A g + Δ).det ≤
        μ ^ d * (1 + Real.sqrt d * ε / (μ * (((d : ℝ) / (d + 1)) ^ 2 * lam))) ^ d *
          (dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)) * A.det) := by
  have hD := two_le_cast hd
  set ls := ((d : ℝ) / (d + 1)) ^ 2 * lam with hlsdef
  have hls : 0 < ls := by positivity
  have hpos : ∀ u, 0 ≤ form A u := fun u =>
    (mul_nonneg hlam.le (dotProduct_self_nonneg' u)).trans (hA u)
  have hgpos := form_pos_of_ge hlam hA hg
  set As := cutMatrix A g
  have hAss : Asᵀ = As := cutMatrix_transpose hAs g
  have hAsl : ∀ u, ls * (u ⬝ᵥ u) ≤ form As u := cutMatrix_ge_lam hd hAs hlam hA hg
  have hμls : 0 < μ * ls := by positivity
  have hBl : ∀ u, μ * ls * (u ⬝ᵥ u) ≤ form (μ • As) u := fun u => by
    rw [form, bil_smul_mat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hAsl u) (by linarith)
  have hlow : ∀ u, (μ - d * ε / ls) * form As u ≤ form (μ • As + Δ) u := fun u => by
    have h := form_add_ge hμls hBl hΔ u
    have he : (1 - d * ε / (μ * ls)) * form (μ • As) u = (μ - d * ε / ls) * form As u := by
      rw [form, bil_smul_mat]
      field_simp
      rfl
    rw [← he]; exact h
  have hge1 : 1 ≤ μ - d * ε / ls := le_trans (by nlinarith) hround
  have hdet : IsUnit A.det := isUnit_det_of_form_ge hlam hA
  refine ⟨fun x hx hcut => ?_, ?_, fun u => ?_, fun u => ?_, ?_⟩
  · have hx' := mem_cut hd hAs hpos hdet hgpos hx hcut
    exact mem_ellipsoid_of_round hδ hround hAsl hlow ht hx'
  · rw [transpose_add, transpose_smul, hAss, hΔs]
  · have h1 := hlow u
    have h2 := hAsl u
    have h3 := dotProduct_self_nonneg' u
    have h4 : 0 ≤ form As u := (mul_nonneg hls.le h3).trans h2
    nlinarith
  · have h1 := abs_form_le_of_entry hΔ u
    have h2 := hAsl u
    have h3 := form_cutMatrix_le hd hgpos u
    have h4 : 0 ≤ form As u := (mul_nonneg hls.le (dotProduct_self_nonneg' u)).trans h2
    have h5 : (d : ℝ) * ε * (u ⬝ᵥ u) ≤ d * ε / ls * form As u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hls]
      have : 0 ≤ (d : ℝ) * ε := by positivity
      nlinarith
    have h6 : form (μ • As + Δ) u ≤ (μ + d * ε / ls) * form As u := by
      simp only [form, bil_add_mat, bil_smul_mat] at h1 h5 h4 ⊢
      have := le_abs_self (bil Δ u u)
      nlinarith
    have h7 : 0 ≤ μ + d * ε / ls := by positivity
    calc form (μ • As + Δ) u ≤ (μ + d * ε / ls) * form As u := h6
      _ ≤ (μ + d * ε / ls) * (dil d * form A u) := mul_le_mul_of_nonneg_left h3 h7
      _ = _ := by ring
  · have h1 := det_add_le (B := μ • As) (by rw [transpose_smul, hAss]) hμls hε hBl hΔ
    rw [det_smul, Fintype.card_fin, det_cutMatrix hgpos.ne'] at h1
    calc (μ • As + Δ).det ≤ μ ^ d * (dil d ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)) * A.det) *
          (1 + Real.sqrt d * ε / (μ * ls)) ^ d := h1
      _ = _ := by ring

end Ellipsoid
