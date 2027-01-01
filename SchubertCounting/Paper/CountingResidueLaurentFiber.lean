module

public import Mathlib.RingTheory.Regular.Flat
public import SchubertCounting.Paper.CountingResidueLiftRegular
public import SchubertCounting.Paper.CountingResidueLaurent

/-! # Base change and localization of Laurent residual equations -/

@[expose] public section

namespace Counting

open IsLocalRing MonoidAlgebra RingTheory.Sequence TensorProduct

variable (R : Type*) [CommRing R] [IsLocalRing R]

/-- Regularity of a sequence is invariant under an isomorphism of its coefficient rings. -/
theorem isWeaklyRegular_ringEquiv_iff {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (f : List A) :
    IsWeaklyRegular A f ↔ IsWeaklyRegular B (f.map e) :=
  e.toAddEquiv.isWeaklyRegular_congr <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun r _ x => e.map_mul r x

/-- Flatness of localization carries a regular sequence on the global reduced
coordinates to the residual localization of the ambient algebra. -/
theorem specialFiberRegular_localizes {A : Type*} [CommRing A] [Algebra R A]
    (q : Ideal A) [q.IsPrime] (f : List A)
    (h : IsWeaklyRegular (A ⧸ specialFiberIdeal R A)
      (f.map (Ideal.Quotient.mk (specialFiberIdeal R A)))) :
    let Aq := Localization.AtPrime q
    let J := specialFiberIdeal R Aq
    IsWeaklyRegular (Aq ⧸ J) ((f.map (algebraMap A Aq)).map (Ideal.Quotient.mk J)) := by
  let Aq := Localization.AtPrime q
  let I := specialFiberIdeal R A
  let J := specialFiberIdeal R Aq
  let T := (A ⧸ I) ⊗[A] Aq
  have eqJ : I.map (algebraMap A Aq) = J := by
    change ((maximalIdeal R).map (algebraMap R A)).map _ = (maximalIdeal R).map _
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let e : (Aq ⧸ J) ≃ₐ[R] T := (Ideal.quotientEquivAlgOfEq R eqJ.symm).trans
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor Aq I).restrictScalars A
      |>.restrictScalars R)
  have hT : IsWeaklyRegular T ((f.map (Ideal.Quotient.mk I)).map (algebraMap (A ⧸ I) T)) :=
    h.of_flat
  have he (x : A) : e (Ideal.Quotient.mk J (algebraMap A Aq x)) =
      algebraMap (A ⧸ I) T (Ideal.Quotient.mk I x) := by
    change (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Aq I)
      (Ideal.quotientEquivAlgOfEq R eqJ.symm (Ideal.Quotient.mk J (algebraMap A Aq x))) = _
    rw [Ideal.quotientEquivAlgOfEq_mk, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := A ⧸ I) (B := Aq) x).symm
  change IsWeaklyRegular (Aq ⧸ J) ((f.map (algebraMap A Aq)).map (Ideal.Quotient.mk J))
  apply (isWeaklyRegular_ringEquiv_iff e.toRingEquiv _).mpr
  simp only [List.map_map]
  have hMaps : e.toRingEquiv ∘ (Ideal.Quotient.mk J ∘ algebraMap A Aq) =
      algebraMap (A ⧸ I) T ∘ Ideal.Quotient.mk I := funext he
  rw [hMaps]
  simpa only [List.map_map] using hT

variable (G : Type*) [CommGroup G]

/-- Coefficientwise reduction of a Laurent polynomial over a local ring. -/
noncomputable def laurentResidue : MonoidAlgebra R G →ₐ[R] MonoidAlgebra (ResidueField R) G :=
  MonoidAlgebra.mapAlgHom G (Algebra.ofId R (ResidueField R))

/-- Coefficientwise Laurent reduction has kernel the extension of the maximal ideal. -/
theorem laurentResidue_ker :
    RingHom.ker (laurentResidue R G).toRingHom = specialFiberIdeal R (MonoidAlgebra R G) := by
  classical
  let φ := laurentResidue R G
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · intro x hx
    have hx0 : φ x = 0 := hx
    have hc (a : G) : residue R (x.coeff a) = 0 := by
      have hh := congrArg (fun z : MonoidAlgebra (ResidueField R) G => z.coeff a) hx0
      simpa [φ, laurentResidue] using hh
    have he : ∑ a ∈ x.coeff.support, single a (x.coeff a) = x := sum_coeff_single x
    rw [← he]
    exact Ideal.sum_mem _ fun a _ => by
      rw [single_eq_algebraMap_mul_of]
      exact Ideal.mul_mem_right _ _
        (Ideal.mem_map_of_mem (algebraMap R _) ((residue_eq_zero_iff _).mp (hc a)))
  · intro r hr
    change φ (algebraMap R (MonoidAlgebra R G) r) = 0
    have hh : algebraMap R (ResidueField R) r = 0 := (residue_eq_zero_iff r).mpr hr
    rw [φ.commutes, IsScalarTower.algebraMap_apply R (ResidueField R) _,
      hh, map_zero]

/-- The special fiber of a Laurent algebra is the Laurent algebra over the residue field. -/
noncomputable def laurentSpecialFiberEquiv :
    (MonoidAlgebra R G ⧸ specialFiberIdeal R (MonoidAlgebra R G)) ≃ₐ[R]
      MonoidAlgebra (ResidueField R) G :=
  (Ideal.quotientEquivAlgOfEq R (laurentResidue_ker R G).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := laurentResidue R G)
      (MonoidAlgebra.map_surjective (M := G) (residue R).toAddMonoidHom residue_surjective))

/-- Polynomial inclusion into the multiplicative exponent-group model of the torus. -/
noncomputable def polynomialToLaurentTorus {ι : Type*} :
    MvPolynomial ι R →ₐ[R] MonoidAlgebra R (Multiplicative (ι → ℤ)) :=
  (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R _).toAlgHom.comp (polynomialToLaurent R)

omit [IsLocalRing R] in
/-- The polynomial inclusion sends a monomial to its corresponding torus monomial. -/
theorem polynomialToLaurentTorus_monomial {ι : Type*} (m : ι →₀ ℕ) (c : R) :
    polynomialToLaurentTorus R (MvPolynomial.monomial m c) =
      single (Multiplicative.ofAdd (ordinaryLaurentExponent m)) c := by
  simp only [polynomialToLaurentTorus, AlgHom.comp_apply, polynomialToLaurent_monomial,
    AlgEquiv.coe_toAlgHom, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]

/-- Polynomial inclusion in the torus chart commutes with reduction of coefficients. -/
theorem laurentResidue_polynomialToLaurentTorus {ι : Type*} (f : MvPolynomial ι R) :
    laurentResidue R (Multiplicative (ι → ℤ)) (polynomialToLaurentTorus R f) =
      polynomialToLaurentTorus (ResidueField R) (f.map (residue R)) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [polynomialToLaurentTorus_monomial, MvPolynomial.map_monomial,
      polynomialToLaurentTorus_monomial]
    exact MonoidAlgebra.mapRingHom_single _ _ _
  | add f g hf hg => simp only [map_add, hf, hg]

end Counting
