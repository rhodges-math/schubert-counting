module

public import SchubertCounting.Ellipsoid.Rounding
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Ellipsoids containing a simplex have large determinant

The ellipsoid method stops because a full-dimensional body inside every iterate keeps the volume
of the iterates from tending to zero. We measure ellipsoids by the determinant of their form
instead of their volume. If `E(A, a)` contains the `d + 1` points `v₀` and `v₀ + mⱼ`, and `M` is
the matrix with columns `mⱼ`, then `det(M)² ≤ (4d)^d det A` (`Ellipsoid.sq_det_le`).

Proof: write `vⱼ − a = A wⱼ` with `wⱼᵀ A wⱼ ≤ 1`. Then `mⱼ = A (wⱼ − w₀)`, and the diagonal entries
of `S = Mᵀ A⁻¹ M` are `(wⱼ − w₀)ᵀ A (wⱼ − w₀) ≤ 4`. The matrix `S` is positive semidefinite with
`det S = det(M)²/det A`, and each of its eigenvalues is at most its trace `≤ 4d`.

## Main results

* `Ellipsoid.sq_det_le`: the determinant bound.
-/

@[expose] public section

namespace Ellipsoid

open Matrix

variable {d : ℕ}

/-- For two points of the unit ball of a positive semidefinite symmetric form, the form of their
difference is at most `4`. -/
theorem form_sub_le_four {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    (hpos : ∀ u, 0 ≤ form A u) {w w' : Fin d → ℝ} (hw : form A w ≤ 1) (hw' : form A w' ≤ 1) :
    form A (w - w') ≤ 4 := by
  have hcs := bil_sq_le hA hpos w w'
  have h1 := hpos w
  have h2 := hpos w'
  have hb : bil A w w' ^ 2 ≤ 1 := by nlinarith
  have hb' : -bil A w w' ≤ 1 := by nlinarith
  simp only [form, bil_sub_left, bil_sub_right, bil_comm hA w' w] at h1 h2 hw hw' ⊢
  linarith

/-- **Determinant bound.** If the ellipsoid `E(A, a)` of a positive definite symmetric `A`
contains `v₀` and the points `v₀ + mⱼ`, where `mⱼ` is column `j` of `M`, then
`det(M)² ≤ (4d)^d det A`. -/
theorem sq_det_le {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) (hApd : A.PosDef)
    {a v₀ : Fin d → ℝ} (M : Matrix (Fin d) (Fin d) ℝ) (h₀ : v₀ ∈ ellipsoid A a)
    (hM : ∀ j, v₀ + (fun i => M i j) ∈ ellipsoid A a) :
    M.det ^ 2 ≤ (4 * d) ^ d * A.det := by
  have hdetpos := hApd.det_pos
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetpos.ne'
  have hpos : ∀ u, 0 ≤ form A u := fun u => by
    have := hApd.posSemidef.dotProduct_mulVec_nonneg u
    simpa [form, bil] using this
  obtain ⟨w₀, hw₀, hq₀⟩ := exists_mulVec_of_mem hU h₀
  have hcol : ∀ j, ∃ w, (fun i => M i j) = A *ᵥ (w - w₀) ∧ form A w ≤ 1 := by
    intro j
    obtain ⟨w, hw, hq⟩ := exists_mulVec_of_mem hU (hM j)
    refine ⟨w, ?_, hq⟩
    rw [mulVec_sub, ← hw, ← hw₀]
    abel
  set S := Mᵀ * A⁻¹ * M with hSdef
  have hS : S.PosSemidef := by
    have := (hApd.inv.posSemidef).conjTranspose_mul_mul_same M
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hdiag : ∀ j, S j j ≤ 4 := by
    intro j
    obtain ⟨w, hw, hq⟩ := hcol j
    have hSj : S j j = (fun i => M i j) ⬝ᵥ (A⁻¹ *ᵥ fun i => M i j) := by
      simp only [hSdef, Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hinv : A⁻¹ *ᵥ (fun i => M i j) = w - w₀ := by
      rw [hw, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
    rw [hSj, hinv, hw]
    have : (A *ᵥ (w - w₀)) ⬝ᵥ (w - w₀) = form A (w - w₀) := by
      rw [dotProduct_comm]; rfl
    rw [this]
    exact form_sub_le_four hA hpos hq hq₀
  have hdetS : S.det = M.det ^ 2 * (A.det)⁻¹ := by
    rw [hSdef, det_mul, det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
    ring
  have htr : S.trace ≤ 4 * d := by
    calc S.trace = ∑ j, S j j := rfl
      _ ≤ ∑ _j : Fin d, (4 : ℝ) := Finset.sum_le_sum fun j _ => hdiag j
      _ = 4 * d := by simp; ring
  have hev := hS.1.det_eq_prod_eigenvalues
  have htrev := hS.1.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hev htrev
  have hnn : ∀ i, 0 ≤ hS.1.eigenvalues i := hS.eigenvalues_nonneg
  have hle : S.det ≤ (4 * d) ^ d := by
    rw [hev]
    calc ∏ i, hS.1.eigenvalues i ≤ ∏ _i : Fin d, (4 * (d : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i _ => hnn i) (fun i _ => ?_)
          calc hS.1.eigenvalues i ≤ ∑ k, hS.1.eigenvalues k :=
                Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
            _ = S.trace := htrev.symm
            _ ≤ 4 * d := htr
      _ = (4 * d) ^ d := by simp
  rw [hdetS] at hle
  have := mul_le_mul_of_nonneg_right hle hdetpos.le
  rwa [mul_assoc, inv_mul_cancel₀ hdetpos.ne', mul_one] at this

end Ellipsoid
