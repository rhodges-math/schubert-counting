module

public import SchubertCounting.Paper.CountingCentralMultivarCoeffMap
public import SchubertCounting.Paper.CountingCyclicSplitFraction
public import SchubertCounting.Paper.CountingRationalVarMap

/-! # Coefficient maps and splitting commute with adjoining central variables -/

@[expose] public section

namespace Counting

open CentralMultivar GaussSeries Matrix MvPolynomial

noncomputable section

variable {D E H S F G J ι : Type*} [DivisionRing D] [DivisionRing E] [DivisionRing H] [Ring S]
  [Field F] [Field G] [Fintype J] [DecidableEq J] [Fintype ι]

/-- Ordinary ground coefficients embedded as constant central fractions. -/
def foldedFractionConst : D →+* Frac D ι :=
  ofPoly.comp AddMonoidAlgebra.singleZeroRingHom

/-- Maps on a central fraction ring agree if they agree on all polynomials. -/
theorem foldedFraction_hom_ext (f g : Frac D ι →+* S)
    (h : ∀ p : Polys D ι, f (ofPoly p) = g (ofPoly p)) : f = g := by
  ext x
  obtain ⟨p, q, hq, hx⟩ := exists_clear_left x
  have hu : IsUnit (f (ofPoly q)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ ofPoly_injective).mpr hq)).map f
  apply hu.mul_left_cancel
  rw [← map_mul, hx, h p, h q, ← map_mul, hx]

/-- The identity of the coefficients induces the identity. -/
@[simp] theorem foldedFraction_map_id :
    mapCoeffs (ι := ι) (RingHom.id D) = RingHom.id (Frac D ι) := by
  apply foldedFraction_hom_ext
  intro p
  rw [mapCoeffs_ofPoly, RingHom.id_apply]
  congr 1
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  exact AddMonoidAlgebra.coeff_mapRingHom _ _ _

/-- The map induced by a composite is the composite of the induced maps. -/
theorem foldedFraction_map_comp (f : D →+* E) (g : E →+* H) :
    mapCoeffs (ι := ι) (g.comp f) = (mapCoeffs g).comp (mapCoeffs f) := by
  apply foldedFraction_hom_ext
  intro p
  simp only [RingHom.comp_apply, mapCoeffs_ofPoly]
  congr 1
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  simp only [AddMonoidAlgebra.coeff_mapRingHom, RingHom.comp_apply]

/-- The induced map sends constants to constants. -/
@[simp] theorem foldedFraction_map_const (f : D →+* E) (x : D) :
    mapCoeffs (ι := ι) f (foldedFractionConst x) = foldedFractionConst (f x) := by
  change mapCoeffs f (ofPoly (AddMonoidAlgebra.single 0 x)) =
    ofPoly (AddMonoidAlgebra.single 0 (f x))
  rw [mapCoeffs_ofPoly, AddMonoidAlgebra.mapRingHom_single]

omit [Fintype ι] in
private theorem foldedSplitPolynomial_single (ρ : D →+* Matrix J J F)
    (n : ι →₀ ℕ) (x : D) (i j : J) :
    splitCentralPolynomial ρ (AddMonoidAlgebra.single n x) i j =
      algebraMap (MvPolynomial ι F) (RationalVarField F ι)
        (MvPolynomial.monomial n (ρ x i j)) := by
  rw [splitCentralPolynomial, RingHom.comp_apply, RingHom.comp_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, AddMonoidAlgebra.mapRingHom_single,
    OrderPrice.splitTensorPolynomial_single]

section Ordered

variable [LinearOrder ι] [WellFoundedLT ι]

/-- Splitting an embedded scalar coefficient is just splitting it before adjoining the variables. -/
theorem foldedFraction_split_const (ρ : D →+* Matrix J J F) (x : D) :
    splitCentralFraction (ι := ι) ρ (foldedFractionConst x) =
      (ρ x).map (algebraMap F (RationalVarField F ι)) := by
  refine Matrix.ext fun i j => ?_
  change splitCentralFraction ρ (ofPoly (AddMonoidAlgebra.single 0 x)) i j = _
  rw [splitCentralFraction_ofPoly, foldedSplitPolynomial_single, MvPolynomial.monomial_zero',
    Matrix.map_apply, IsScalarTower.algebraMap_apply F (MvPolynomial ι F),
      MvPolynomial.algebraMap_eq]

/-- A compatible coefficient-field extension commutes with the ordinary split representation. -/
theorem foldedFraction_split_map (ρ : D →+* Matrix J J F) (ρ' : E →+* Matrix J J G)
    (f : D →+* E) (g : F →+* G) (h : ∀ x, ρ' (f x) = (ρ x).map g)
    (x : Frac D ι) :
    splitCentralFraction ρ' (mapCoeffs f x) =
      (splitCentralFraction ρ x).map (rationalVarMap g ι) := by
  let F₁ := (splitCentralFraction (ι := ι) ρ').comp (mapCoeffs f)
  let F₂ := (rationalVarMap g ι).mapMatrix.comp (splitCentralFraction ρ)
  change F₁ x = F₂ x
  suffices hf : F₁ = F₂ by rw [hf]
  apply foldedFraction_hom_ext
  intro p
  have hh (q : Polys D ι) : F₁ (ofPoly q) =
      splitCentralPolynomial ρ' (AddMonoidAlgebra.mapRingHom (ι →₀ ℕ) f q) := by
    simp only [F₁, RingHom.comp_apply, mapCoeffs_ofPoly, splitCentralFraction_ofPoly]
  have hh' (q : Polys D ι) : F₂ (ofPoly q) =
      (splitCentralPolynomial ρ q).map (rationalVarMap g ι) := by
    simp only [F₂, RingHom.comp_apply, splitCentralFraction_ofPoly, RingHom.mapMatrix_apply]
  rw [hh, hh']
  classical
  rw [← AddMonoidAlgebra.sum_coeff_single p]
  change (splitCentralPolynomial ρ').comp (AddMonoidAlgebra.mapRingHom (ι →₀ ℕ) f)
    (∑ a ∈ p.coeff.support, AddMonoidAlgebra.single a (p.coeff a)) =
    ((rationalVarMap g ι).mapMatrix.comp (splitCentralPolynomial ρ))
      (∑ a ∈ p.coeff.support, AddMonoidAlgebra.single a (p.coeff a))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => Matrix.ext fun i j => ?_
  simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    AddMonoidAlgebra.mapRingHom_single, foldedSplitPolynomial_single, rationalVarMap_polynomial,
    MvPolynomial.map_monomial, h]

end Ordered
end
end Counting
