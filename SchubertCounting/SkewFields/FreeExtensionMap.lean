module

public import SchubertCounting.SkewFields.FreeExtension
public import SchubertCounting.SkewFields.Constants

/-!
# Extending coefficients in successive free groups

A homomorphism of coefficient division rings acts coefficientwise on the
series and preserves the rational division subring. In the two-group field it
maps both families of letters to the corresponding families of letters.
-/

@[expose] public section

namespace SkewFields

namespace MNSeries

variable {G R S : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  [Ring R] [Ring S]

/-- Coefficient maps send monomials to monomials with the same group element. -/
@[simp] theorem mapCoeffHom_single (φ : R →+* S) (g : G) (x : R) :
    mapCoeffHom φ (single g x) = single g (φ x) := by
  ext h
  rw [coeff_mapCoeffHom, coeff_single, coeff_single]
  split_ifs <;> simp

/-- Coefficient maps send constant series to constant series. -/
@[simp] theorem mapCoeffHom_const (φ : R →+* S) (x : R) :
    mapCoeffHom φ (C (G := G) x) = C (φ x) := by
  simp only [C_apply, mapCoeffHom_single]

/-- Coefficient maps preserve a group element viewed as a monomial. -/
@[simp] theorem mapCoeffHom_of (φ : R →+* S) (g : G) :
    mapCoeffHom φ (of g) = of g := by
  simp only [of_apply, mapCoeffHom_single, map_one]

end MNSeries

noncomputable section

namespace FreeExtension

variable {E F ι : Type*} [DivisionRing E] [DivisionRing F]
  [LinearOrder ι] [WellFoundedLT ι]

/-- Mapping coefficients by `φ` sends the free extension over `E` into the free extension
over `F`. -/
theorem map_mem (φ : E →+* F) {x : MNSeries (CostGroup ι 0) E}
    (hx : x ∈ freeExtension E ι) : MNSeries.mapCoeffHom φ x ∈ freeExtension F ι := by
  suffices freeExtension E ι ≤ (freeExtension F ι).comap (MNSeries.mapCoeffHom φ) from this hx
  apply Subfield.closure_le.mpr
  rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
  · change MNSeries.mapCoeffHom φ (MNSeries.C c) ∈ freeExtension F ι
    rw [MNSeries.mapCoeffHom_const]
    exact Subfield.subset_closure (Or.inl ⟨φ c, rfl⟩)
  · change MNSeries.mapCoeffHom φ (magnusLetter i) ∈ freeExtension F ι
    rw [magnusLetter, MNSeries.mapCoeffHom_of]
    exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

/-- Apply a coefficient homomorphism to the free extension. -/
def mapCoeffs (φ : E →+* F) : FreeExtension E ι →+* FreeExtension F ι :=
  ((MNSeries.mapCoeffHom φ).comp seriesIncl).codRestrict (freeExtension F ι)
    fun x => map_mem φ x.2

/-- The map of free extensions acts coefficientwise on the ambient series. -/
@[simp] theorem seriesIncl_mapCoeffs (φ : E →+* F) (x : FreeExtension E ι) :
    seriesIncl (mapCoeffs φ x) = MNSeries.mapCoeffHom φ (seriesIncl x) := rfl

/-- The map of free extensions extends the given coefficient homomorphism. -/
@[simp] theorem mapCoeffs_coeffIncl (φ : E →+* F) (x : E) :
    mapCoeffs φ (coeffIncl (ι := ι) x) = coeffIncl (φ x) := by
  apply Subtype.ext
  change MNSeries.mapCoeffHom φ (MNSeries.C x) = MNSeries.C (φ x)
  rw [MNSeries.mapCoeffHom_const]

/-- The map of free extensions sends each letter to the corresponding letter. -/
@[simp] theorem mapCoeffs_letter (φ : E →+* F) (i : ι) :
    mapCoeffs φ (letter i) = letter i := by
  apply Subtype.ext
  change MNSeries.mapCoeffHom φ (magnusLetter i) = magnusLetter i
  simp only [magnusLetter, MNSeries.mapCoeffHom_of]

/-- A central coefficient remains central after adjoining a new group of letters. -/
theorem coeffIncl_central (x : E) (hx : ∀ a : E, Commute x a) (f : FreeExtension E ι) :
    Commute (coeffIncl x) f := by
  apply Subtype.ext
  change MNSeries.C x * seriesIncl f = seriesIncl f * MNSeries.C x
  ext g
  rw [MNSeries.C_apply, MNSeries.coeff_single_mul, MNSeries.coeff_mul_single,
    inv_one, one_mul, mul_one]
  exact hx _

end FreeExtension

namespace TwoGroupField

variable {k K ι κ : Type*} [Field k] [Field K]
  [LinearOrder ι] [WellFoundedLT ι] [LinearOrder κ] [WellFoundedLT κ]

/-- Extension of the ground field in both levels of the series. -/
def extend (φ : k →+* K) : TwoGroupField k ι κ →+* TwoGroupField K ι κ :=
  FreeExtension.mapCoeffs (FreeExtension.mapCoeffs φ)

/-- The extension of the ground field agrees with its given map on constants. -/
@[simp] theorem extend_const (φ : k →+* K) (x : k) :
    extend (ι := ι) (κ := κ) φ (const x) = const (φ x) := by
  change FreeExtension.mapCoeffs (FreeExtension.mapCoeffs (ι := ι) φ)
    (FreeExtension.coeffIncl (ι := κ) (FreeExtension.coeffIncl x)) =
      FreeExtension.coeffIncl (FreeExtension.coeffIncl (φ x))
  rw [FreeExtension.mapCoeffs_coeffIncl, FreeExtension.mapCoeffs_coeffIncl]

/-- Extension of the ground field preserves the first family of letters. -/
@[simp] theorem extend_firstLetter (φ : k →+* K) (i : ι) :
    extend (κ := κ) φ (firstLetter i) = firstLetter i := by
  change FreeExtension.mapCoeffs (FreeExtension.mapCoeffs (ι := ι) φ)
    (FreeExtension.coeffIncl (ι := κ) (FreeExtension.letter i)) =
      FreeExtension.coeffIncl (FreeExtension.letter i)
  rw [FreeExtension.mapCoeffs_coeffIncl, FreeExtension.mapCoeffs_letter]

/-- Extension of the ground field preserves the second family of letters. -/
@[simp] theorem extend_secondLetter (φ : k →+* K) (j : κ) :
    extend (ι := ι) φ (secondLetter j) = secondLetter j :=
  FreeExtension.mapCoeffs_letter _ _

/-- Extension of the ground field preserves letters indexed by their group. -/
@[simp] theorem extend_letter (φ : k →+* K) (j : ι ⊕ κ) :
    extend φ (letter j) = letter j := by
  cases j with
  | inl i => exact extend_firstLetter φ i
  | inr i => exact extend_secondLetter φ i

/-- The ground field lies in the center of the two-group division ring. -/
theorem const_central (x : k) (f : TwoGroupField k ι κ) : Commute (const x) f :=
  FreeExtension.coeffIncl_central _ (FreeExtension.coeffIncl_central x (mul_comm x)) f

/-- The algebra structure induced by the central ground field. -/
abbrev algebra : Algebra k (TwoGroupField k ι κ) :=
  const.toAlgebra' const_central

end TwoGroupField

end

end SkewFields
