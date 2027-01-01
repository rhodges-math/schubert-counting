module

public import SchubertCounting.Paper.CountingPerturbEquivariantPoly
public import SchubertCounting.Paper.CountingPerturbEquivariantResidue

/-! # Equivariance identities under changes of coefficients

For a polynomial matrix `P` and a polynomial `D` in the entries of `b`, with coefficients in a
ring `R` receiving `ℂ` through `f`, `Counting.IsPolyEquivariant P D f` states the identities
`P_{il}(u b u⁻¹) D(b) = (u P u⁻¹)_{il} D(u b u⁻¹)` for all `u ∈ GL_h(ℂ)`, which express
equivariance of `P / D` (`Counting.isConjEquivariant_div_iff`). They are preserved by every
change of coefficients, reflected by injective ones (`Counting.isPolyEquivariant_map_iff`), and
preserved by scaling `P` and `D` by constants (`Counting.IsPolyEquivariant.smul`).
-/

@[expose] public section

namespace Counting

open MvPolynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {J ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A constant unit over `ℂ` as a unit over `R`. -/
abbrev unitMap (f : ℂ →+* R) (u : (Matrix ι ι ℂ)ˣ) : (Matrix ι ι R)ˣ :=
  Units.map f.mapMatrix.toMonoidHom u

/-- The polynomial identities expressing `GL_h(ℂ)`-equivariance of `P / D`. -/
def IsPolyEquivariant (P : Matrix ι ι (MvPolynomial (J × ι × ι) R))
    (D : MvPolynomial (J × ι × ι) R) (f : ℂ →+* R) : Prop :=
  ∀ u : (Matrix ι ι ℂ)ˣ, ∀ i l,
    conjPoly (unitMap f u) (P i l) * D = conjMat (unitMap f u) P i l * conjPoly (unitMap f u) D

/-- Changing the coefficients of a mapped constant unit. -/
theorem map_unitMap (g : R →+* S) (f : ℂ →+* R) (u : (Matrix ι ι ℂ)ˣ) :
    Units.map g.mapMatrix.toMonoidHom (unitMap f u) = unitMap (g.comp f) u := by
  ext i l
  simp

/-- The left side of the identities after a change of coefficients. -/
theorem map_polyEq_left (g : R →+* S) (f : ℂ →+* R) (u : (Matrix ι ι ℂ)ˣ)
    (P : Matrix ι ι (MvPolynomial (J × ι × ι) R)) (D : MvPolynomial (J × ι × ι) R) (i l : ι) :
    map g (conjPoly (unitMap f u) (P i l) * D) =
      conjPoly (unitMap (g.comp f) u) (map g (P i l)) * map g D := by
  rw [map_mul, map_conjPoly, map_unitMap]

/-- The right side of the identities after a change of coefficients. -/
theorem map_polyEq_right (g : R →+* S) (f : ℂ →+* R) (u : (Matrix ι ι ℂ)ˣ)
    (P : Matrix ι ι (MvPolynomial (J × ι × ι) R)) (D : MvPolynomial (J × ι × ι) R) (i l : ι) :
    map g (conjMat (unitMap f u) P i l * conjPoly (unitMap f u) D) =
      conjMat (unitMap (g.comp f) u) (P.map (map g)) i l *
        conjPoly (unitMap (g.comp f) u) (map g D) := by
  rw [map_mul, map_conjPoly, map_unitMap]
  congr 1
  simp [conjMat, Matrix.mul_apply, Units.coe_map_inv]

/-- The identities are preserved by a change of coefficients and reflected by an injective
one. -/
theorem isPolyEquivariant_map_iff (g : R →+* S) (hg : Function.Injective g) (f : ℂ →+* R)
    (P : Matrix ι ι (MvPolynomial (J × ι × ι) R)) (D : MvPolynomial (J × ι × ι) R) :
    IsPolyEquivariant (P.map (map g)) (map g D) (g.comp f) ↔ IsPolyEquivariant P D f := by
  refine forall_congr' fun u => forall_congr' fun i => forall_congr' fun l => ?_
  rw [← (map_injective g hg).eq_iff (a := conjPoly (unitMap f u) (P i l) * D),
    map_polyEq_left, map_polyEq_right]
  rfl

/-- The identities are preserved by a change of coefficients. -/
theorem IsPolyEquivariant.map {f : ℂ →+* R} {P : Matrix ι ι (MvPolynomial (J × ι × ι) R)}
    {D : MvPolynomial (J × ι × ι) R} (h : IsPolyEquivariant P D f) (g : R →+* S) :
    IsPolyEquivariant (P.map (MvPolynomial.map g)) (MvPolynomial.map g D) (g.comp f) := by
  intro u i l
  have := congrArg (MvPolynomial.map g) (h u i l)
  rw [map_polyEq_left, map_polyEq_right] at this
  exact this

/-- The identities are preserved by scaling `P` and `D` by constants. -/
theorem IsPolyEquivariant.smul {f : ℂ →+* R} {P : Matrix ι ι (MvPolynomial (J × ι × ι) R)}
    {D : MvPolynomial (J × ι × ι) R} (h : IsPolyEquivariant P D f) (a b : R) :
    IsPolyEquivariant ((MvPolynomial.C a : MvPolynomial (J × ι × ι) R) • P)
      (MvPolynomial.C b * D) f := by
  intro u i l
  have := h u i l
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, conjPoly_C, conjPoly_C, conjMat,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← conjMat]
  linear_combination (MvPolynomial.C a * MvPolynomial.C b) * this

end

end Counting
