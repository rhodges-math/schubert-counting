module

public import SchubertCounting.Paper.CountingPerturbEquivariantCore
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Equivariant rational matrices over `ℂ`, in polynomial form

Over `ℂ`, a nonzero matrix of rational functions in the entries of `b` that is equivariant under
simultaneous conjugation by `GL_h(ℂ)` is invertible (`Counting.det_ne_zero_of_GL`): the clock
and shift for a primitive `h`th root of unity are among the conjugations.

Writing the matrix as `P / D` with a polynomial matrix `P` and a common denominator `D`,
equivariance becomes the polynomial identities `P_{il}(u b u⁻¹) D(b) = (u P u⁻¹)_{il} D(u b u⁻¹)`
(`Counting.isConjEquivariant_div_iff`), and then `det P ≠ 0` (`Counting.det_ne_zero_of_poly`).
-/

@[expose] public section

namespace Counting

open MvPolynomial

noncomputable section

section Div

variable {R : Type*} [CommRing R] [IsDomain R] {J ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quotient of a polynomial matrix by a common denominator. -/
def polyDiv (P : Matrix ι ι (MvPolynomial (J × ι × ι) R)) (D : MvPolynomial (J × ι × ι) R) :
    Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) R)) :=
  Matrix.of fun i l => algebraMap _ _ (P i l) / algebraMap _ _ D

/-- The polynomial matrix `u P u⁻¹` for a constant unit `u`. -/
def conjMat (u : (Matrix ι ι R)ˣ) (P : Matrix ι ι (MvPolynomial (J × ι × ι) R)) :
    Matrix ι ι (MvPolynomial (J × ι × ι) R) :=
  (u : Matrix ι ι R).map MvPolynomial.C * P * (↑u⁻¹ : Matrix ι ι R).map MvPolynomial.C

/-- Conjugating a quotient by a constant matrix conjugates its numerator. -/
theorem conj_mul_polyDiv (u : (Matrix ι ι R)ˣ) (P : Matrix ι ι (MvPolynomial (J × ι × ι) R))
    (D : MvPolynomial (J × ι × ι) R) (i l : ι) :
    ((u : Matrix ι ι R).map (algebraMap R (FractionRing (MvPolynomial (J × ι × ι) R))) *
      polyDiv P D * (↑u⁻¹ : Matrix ι ι R).map (algebraMap R _) :
        Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) R))) i l =
      algebraMap _ _ (conjMat u P i l) / algebraMap _ _ D := by
  simp only [polyDiv, conjMat, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_sum,
    map_mul, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hC : ∀ r : R, algebraMap R (FractionRing (MvPolynomial (J × ι × ι) R)) r =
      algebraMap (MvPolynomial (J × ι × ι) R) _ (MvPolynomial.C r) := fun r => by
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial (J × ι × ι) R)
      (FractionRing (MvPolynomial (J × ι × ι) R)), algebraMap_eq]
  simp only [hC]
  ring

/-- Equivariance of a quotient `P / D` as polynomial identities. -/
theorem isConjEquivariant_div_iff (u : (Matrix ι ι R)ˣ)
    (P : Matrix ι ι (MvPolynomial (J × ι × ι) R)) {D : MvPolynomial (J × ι × ι) R} (hD : D ≠ 0) :
    IsConjEquivariant u (polyDiv P D) ↔
      ∀ i l, conjPoly u (P i l) * D = conjMat u P i l * conjPoly u D := by
  have hinj := IsFractionRing.injective (MvPolynomial (J × ι × ι) R)
    (FractionRing (MvPolynomial (J × ι × ι) R))
  have hD' : algebraMap _ (FractionRing (MvPolynomial (J × ι × ι) R)) D ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hD
  have hcD : algebraMap _ (FractionRing (MvPolynomial (J × ι × ι) R)) (conjPoly u D) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr ((map_ne_zero_iff _ (conjPoly_injective u)).mpr hD)
  rw [IsConjEquivariant, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun l => ?_
  rw [Matrix.map_apply, conj_mul_polyDiv, polyDiv, Matrix.of_apply, map_div₀,
    conjFrac_algebraMap, conjFrac_algebraMap, div_eq_div_iff hcD hD', ← map_mul, ← map_mul]
  exact hinj.eq_iff

end Div

variable {J ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **The residue step over `ℂ`.** A nonzero matrix of rational functions in the entries of `b`
that is equivariant under simultaneous conjugation by `GL_h(ℂ)` is invertible. -/
theorem det_ne_zero_of_GL (M : Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) ℂ)))
    (hM : M ≠ 0) (hG : ∀ u : (Matrix ι ι ℂ)ˣ, IsConjEquivariant u M) : M.det ≠ 0 := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  let e : ι ≃ ZMod (Fintype.card ι) :=
    (Fintype.equivFin ι).trans (ZMod.finEquiv (Fintype.card ι)).toEquiv
  have hζ := Complex.isPrimitiveRoot_exp (Fintype.card ι) (NeZero.ne _)
  exact det_ne_zero_of_conj e (AddChar.zmodChar_primitive_of_primitive_root _ hζ) M hM
    (hG _) (hG _)

/-- **The residue step in polynomial form.** If a nonzero polynomial matrix `P` and a nonzero
polynomial `D` over `ℂ` satisfy the identities expressing equivariance of `P / D` under
`GL_h(ℂ)`, then `det P ≠ 0`. -/
theorem det_ne_zero_of_poly (P : Matrix ι ι (MvPolynomial (J × ι × ι) ℂ)) (hP : P ≠ 0)
    {D : MvPolynomial (J × ι × ι) ℂ} (hD : D ≠ 0)
    (hG : ∀ u : (Matrix ι ι ℂ)ˣ, ∀ i l, conjPoly u (P i l) * D = conjMat u P i l * conjPoly u D) :
    P.det ≠ 0 := by
  have hinj := IsFractionRing.injective (MvPolynomial (J × ι × ι) ℂ)
    (FractionRing (MvPolynomial (J × ι × ι) ℂ))
  have hD' : algebraMap _ (FractionRing (MvPolynomial (J × ι × ι) ℂ)) D ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hD
  have hM : polyDiv P D ≠ 0 := by
    intro h
    apply hP
    refine Matrix.ext fun i l => ?_
    have h1 := congrFun (congrFun h i) l
    rw [polyDiv, Matrix.of_apply, Matrix.zero_apply, div_eq_zero_iff, or_iff_left hD',
      map_eq_zero_iff _ hinj] at h1
    exact h1
  have hdet := det_ne_zero_of_GL (polyDiv P D) hM
    (fun u => (isConjEquivariant_div_iff u P hD).mpr (hG u))
  have h2 : polyDiv P D = (algebraMap _ (FractionRing (MvPolynomial (J × ι × ι) ℂ)) D)⁻¹ •
      (algebraMap _ _).mapMatrix P := by
    ext i l
    simp [polyDiv, div_eq_inv_mul]
  rw [h2, Matrix.det_smul, ← RingHom.map_det] at hdet
  intro h0
  apply hdet
  rw [h0, map_zero, mul_zero]

end

end Counting
