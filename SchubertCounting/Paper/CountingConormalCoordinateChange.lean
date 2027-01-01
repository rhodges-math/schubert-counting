module

public import SchubertCounting.Paper.CountingConormalIdealOverlap

/-! # Changing between frame covectors and standard-basis endomorphisms -/

@[expose] public section

namespace Counting

open MvPolynomial Matrix
open scoped Matrix

noncomputable section

variable {k : Type*} [CommRing k] {ι : Type*} {n : ℕ}
local notation "Idx" => ConormalChartIndex ι n
local notation "P" => MvPolynomial Idx k
local notation "Mat" => Matrix (Fin n) (Fin n)

/-- Convert matrix-coordinate functions to their expressions using frame covectors. -/
def conormalStandardToFrame (w : ι → Equiv.Perm (Fin n)) : P →ₐ[k] P :=
  MvPolynomial.aeval (Sum.elim (fun p => MvPolynomial.X (.inl p))
    (fun p => conormalChartMatrix w MvPolynomial.X p.1 p.2.1 p.2.2))

/-- Express frame covectors using the inverse pivot frame and matrix-coordinate functions. -/
def conormalFrameToStandard (w : ι → Equiv.Perm (Fin n)) : P →ₐ[k] P :=
  MvPolynomial.aeval (Sum.elim (fun p => MvPolynomial.X (.inl p)) (fun p =>
    ((conormalChartFrame w MvPolynomial.X p.1)⁻¹ * conormalChartCovector MvPolynomial.X p.1)ᵀ
      p.2.1 p.2.2))

/-- The change to frame coordinates on the variables. -/
theorem conormalStandardToFrame_variable (w : ι → Equiv.Perm (Fin n)) (p : Idx) :
    conormalStandardToFrame (k := k) w (MvPolynomial.X p) =
      Sum.elim (fun p => MvPolynomial.X (.inl p))
        (fun p => conormalChartMatrix w MvPolynomial.X p.1 p.2.1 p.2.2) p :=
  MvPolynomial.aeval_X _ _

/-- The change back to matrix coordinates on the variables. -/
theorem conormalFrameToStandard_variable (w : ι → Equiv.Perm (Fin n)) (p : Idx) :
    conormalFrameToStandard (k := k) w (MvPolynomial.X p) =
      Sum.elim (fun p => MvPolynomial.X (.inl p)) (fun p =>
        ((conormalChartFrame w MvPolynomial.X p.1)⁻¹ * conormalChartCovector MvPolynomial.X p.1)ᵀ
          p.2.1 p.2.2) p :=
  MvPolynomial.aeval_X _ _

private theorem conormalChartFrame_map_of_inl (w : ι → Equiv.Perm (Fin n)) (f : P →ₐ[k] P)
    (h : ∀ p, f (MvPolynomial.X (.inl p)) = MvPolynomial.X (.inl p)) (a : ι) :
    (conormalChartFrame w MvPolynomial.X a).map f = conormalChartFrame w MvPolynomial.X a := by
  change (conormalChartFrame w MvPolynomial.X a).map f.toRingHom = _
  rw [conormalChartFrame_map_ringHom f.toRingHom, conormalChartFrame, conormalChartFrame]
  congr 1
  ext i j
  by_cases hji : j < i
  · simp [conormalChartUnipotent, hji, h]
  · simp [conormalChartUnipotent, hji]

private theorem conormalStandardToFrame_map_frame (w : ι → Equiv.Perm (Fin n)) (a : ι) :
    (conormalChartFrame w MvPolynomial.X a : Mat P).map (conormalStandardToFrame w) =
      conormalChartFrame w MvPolynomial.X a :=
  conormalChartFrame_map_of_inl w (conormalStandardToFrame w)
    (fun p => conormalStandardToFrame_variable w (.inl p)) a

private theorem conormalFrameToStandard_map_frame (w : ι → Equiv.Perm (Fin n)) (a : ι) :
    (conormalChartFrame w MvPolynomial.X a : Mat P).map (conormalFrameToStandard w) =
      conormalChartFrame w MvPolynomial.X a :=
  conormalChartFrame_map_of_inl w (conormalFrameToStandard w)
    (fun p => conormalFrameToStandard_variable w (.inl p)) a

private theorem conormalStandardToFrame_map_coordinates (w : ι → Equiv.Perm (Fin n)) (a : ι) :
    (conormalChartCovector (MvPolynomial.X (R := k)) a).map (conormalStandardToFrame w) =
      conormalChartMatrix w MvPolynomial.X a :=
  Matrix.ext fun i j => conormalStandardToFrame_variable w (.inr (a, i, j))

private theorem conormalFrameToStandard_map_coordinates (w : ι → Equiv.Perm (Fin n)) (a : ι) :
    (conormalChartCovector (MvPolynomial.X (R := k)) a).map (conormalFrameToStandard w) =
      ((conormalChartFrame w MvPolynomial.X a)⁻¹ * conormalChartCovector MvPolynomial.X a)ᵀ :=
  Matrix.ext fun i j => conormalFrameToStandard_variable w (.inr (a, i, j))

/-- Changing from frame to standard coordinates and back is the identity. -/
theorem conormalStandardToFrame_comp (w : ι → Equiv.Perm (Fin n)) :
    (conormalStandardToFrame (k := k) w).comp (conormalFrameToStandard w) = AlgHom.id k P := by
  apply MvPolynomial.algHom_ext
  intro p
  cases p with
  | inl p =>
    change conormalStandardToFrame w (conormalFrameToStandard w (MvPolynomial.X (.inl p))) = _
    rw [conormalFrameToStandard_variable, Sum.elim_inl, conormalStandardToFrame_variable]
    rfl
  | inr p =>
    obtain ⟨a, i, j⟩ := p
    let G := conormalChartFrame w (MvPolynomial.X (R := k)) a
    let C : Mat P := conormalChartCovector (MvPolynomial.X (R := k)) a
    let q := conormalStandardToFrame (k := k) w
    have h : (((G⁻¹ * C)ᵀ).map q) = C := by
      have hD : IsUnit G.det := conormalChartFrame_det_isUnit w MvPolynomial.X a
      have hG : G.map q.toRingHom = G := conormalStandardToFrame_map_frame w a
      have hC : C.map q.toRingHom = G * Cᵀ := conormalStandardToFrame_map_coordinates w a
      change ((G⁻¹ * C).map q.toRingHom)ᵀ = C
      rw [Matrix.map_mul, Matrix.map_nonsing_inv_of_isUnit_det q.toRingHom G hD, hG, hC,
        Matrix.nonsing_inv_mul_cancel_left _ _ hD, Matrix.transpose_transpose]
    change q (conormalFrameToStandard w (MvPolynomial.X (.inr (a, i, j)))) = _
    rw [conormalFrameToStandard_variable, Sum.elim_inr]
    exact congr_fun (congr_fun h i) j

/-- Changing from standard to frame coordinates and back is the identity. -/
theorem conormalFrameToStandard_comp (w : ι → Equiv.Perm (Fin n)) :
    (conormalFrameToStandard (k := k) w).comp (conormalStandardToFrame w) = AlgHom.id k P := by
  apply MvPolynomial.algHom_ext
  intro p
  cases p with
  | inl p =>
    change conormalFrameToStandard w (conormalStandardToFrame w (MvPolynomial.X (.inl p))) = _
    rw [conormalStandardToFrame_variable, Sum.elim_inl, conormalFrameToStandard_variable]
    rfl
  | inr p =>
    obtain ⟨a, i, j⟩ := p
    let G := conormalChartFrame w (MvPolynomial.X (R := k)) a
    let C : Mat P := conormalChartCovector (MvPolynomial.X (R := k)) a
    let q := conormalFrameToStandard (k := k) w
    have h : (G * Cᵀ).map q = C := by
      rw [Matrix.map_mul]
      change G.map q * (C.map q)ᵀ = C
      rw [conormalFrameToStandard_map_frame, conormalFrameToStandard_map_coordinates,
        Matrix.transpose_transpose,
        Matrix.mul_nonsing_inv_cancel_left _ _ (conormalChartFrame_det_isUnit w _ a)]
    change q (conormalStandardToFrame w (MvPolynomial.X (.inr (a, i, j)))) = _
    rw [conormalStandardToFrame_variable, Sum.elim_inr]
    exact congr_fun (congr_fun h i) j

/-- Over a pivot chart the two affine matrix presentations are isomorphic. -/
def conormalFrameCoordinateEquiv (w : ι → Equiv.Perm (Fin n)) : P ≃ₐ[k] P :=
  AlgEquiv.ofAlgHom (conormalStandardToFrame w) (conormalFrameToStandard w)
    (conormalStandardToFrame_comp w) (conormalFrameToStandard_comp w)

end

end Counting
