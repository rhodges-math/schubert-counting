module

public import SchubertCounting.Paper.CountingDeodharRichardsonIntegral
public import SchubertCounting.Paper.CountingDeodharAffinePoints
public import SchubertCounting.Paper.CountingDeodharOpenPoints
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # The principal-open localization to which the insertion-word torus maps -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial

noncomputable section

universe u
variable {n : ℕ} (k : Type u) [Field k] (a z : Equiv.Perm (Fin n))

local notation "B" => RichardsonCellRing k a z
local notation "L" => DeodharTorusRing k a z
local notation "Ω" => AlgebraicClosure k

/-- The coordinate ring of the torus is of finite type. -/
instance deodharTorusRing_finiteType : Algebra.FiniteType k L := by
  let : Algebra.FinitePresentation k L := multiplicativeLaurent_finitePresentation k
  infer_instance

/-- The coordinate ring of the torus is a domain. -/
instance deodharTorusRing_isDomain : IsDomain L := by
  let ι := Fin (paramCount a z)
  let : Algebra (MvPolynomial ι k) L := (polynomialToLaurentTorus k).toRingHom.toAlgebra
  let : IsLocalization.Away (∏ i : ι, (X i : MvPolynomial ι k)) L :=
    polynomialToLaurentTorus_isLocalization k
  have h : (∏ i : ι, (X i : MvPolynomial ι k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero (R := k) i
  exact IsLocalization.Away.isDomain L h

/-- A choice of readback data for the geometric points of the affine cell. -/
def deodharGeometricReadback (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    DeodharReadback Ω a z :=
  Classical.choice (nonempty_deodharReadback (A := Ω) a z hz)

/-- The principal-open function in the affine Richardson ring. -/
def deodharOpenElement (hz : (permutationCoxeterSystem n).BruhatLE z a) : B :=
  deodharReadValue (deodharGeometricReadback k a z hz).observationData
    (richardsonPointFrame a z (AlgHom.id k B))

/-- The value of the principal-open function at a point is the readback value of its frame. -/
theorem deodharOpenElement_eval (hz : (permutationCoxeterSystem n).BruhatLE z a)
    {A : Type u} [CommRing A] [Algebra k A] (p : B →ₐ[k] A) :
    p (deodharOpenElement k a z hz) =
      deodharReadValue (deodharGeometricReadback k a z hz).observationData
          (richardsonPointFrame a z p) := by
  change p.toRingHom (deodharReadValue _ (richardsonPointFrame a z (AlgHom.id k B))) = _
  rw [deodharReadValue_map, richardsonPointFrame_map, AlgHom.comp_id]

/-- The principal-open function becomes a unit on the torus. -/
theorem deodharOpenElement_image_isUnit (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    IsUnit (deodharTorusComorphism k a z hz (deodharOpenElement k a z hz)) := by
  apply (isUnit_iff_all_algClosure_points_ne_zero (k := k) _).mpr
  intro f
  change (f.comp (deodharTorusComorphism k a z hz)) (deodharOpenElement k a z hz) ≠ 0
  rw [deodharOpenElement_eval]
  exact ((deodharGeometricReadback k a z hz).read_torusPoint hz f).1.ne_zero

/-- The principal-open function is nonzero. -/
theorem deodharOpenElement_ne_zero (hz : (permutationCoxeterSystem n).BruhatLE z a) :
    deodharOpenElement k a z hz ≠ 0 := by
  intro e
  have h := deodharOpenElement_image_isUnit k a z hz
  rw [e, map_zero] at h
  exact h.ne_zero rfl

/-- The regular functions on the indicated principal open. -/
abbrev DeodharOpenRing (hz : (permutationCoxeterSystem n).BruhatLE z a) :=
  Localization.Away (deodharOpenElement k a z hz)

variable (hz : (permutationCoxeterSystem n).BruhatLE z a)

local notation "C" => DeodharOpenRing k a z hz

/-- The localized coordinate ring of the open Richardson stratum is a domain. -/
instance deodharOpenRing_isDomain :
    IsDomain C := by
  let : IsDomain B := richardsonCellRing_isDomain k a z hz
  exact IsLocalization.Away.isDomain C (deodharOpenElement_ne_zero k a z hz)

/-- The structure map from regular functions on the affine stratum to the open. -/
def deodharOpenRestriction : B →ₐ[k] C :=
  IsScalarTower.toAlgHom k B C

/-- Pullback of functions along the torus map into the principal open. -/
def deodharOpenPullback : C →ₐ[k] L :=
  IsLocalization.Away.liftAlgHom (deodharOpenElement k a z hz)
    (deodharOpenElement_image_isUnit k a z hz)

private theorem awayLift_comp_toAlgHom {k' R S : Type*} [CommRing k'] [CommRing R] [CommRing S]
    [Algebra k' R] [Algebra k' S] (x : R) (f : R →ₐ[k'] S) (hx : IsUnit (f x)) :
    (IsLocalization.Away.liftAlgHom (S := Localization.Away x) x hx).comp
      (IsScalarTower.toAlgHom k' R (Localization.Away x)) = f :=
  AlgHom.ext (IsLocalization.Away.lift_eq x hx)

/-- Pullback extends the torus map on the coordinate ring of the entire stratum. -/
theorem deodharOpenPullback_comp_restriction :
    (deodharOpenPullback k a z hz).comp (deodharOpenRestriction k a z hz) =
      deodharTorusComorphism k a z hz :=
  awayLift_comp_toAlgHom (deodharOpenElement k a z hz) (deodharTorusComorphism k a z hz)
    (deodharOpenElement_image_isUnit k a z hz)

/-- The readback value of the universal frame is a unit on the principal open. -/
theorem deodharOpenRestriction_readValue_isUnit :
    IsUnit (deodharReadValue (deodharGeometricReadback k a z hz).observationData
      (richardsonPointFrame a z (deodharOpenRestriction k a z hz))) := by
  rw [← deodharOpenElement_eval k a z hz]
  exact IsLocalization.Away.algebraMap_isUnit _

end

end Counting
