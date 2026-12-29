import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.TangentSpace.Basic

/-! # Proper schemes with zero tangent spaces are finite and reduced -/

namespace Counting

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace.IrreducibleCloseds

universe u

attribute [local instance] specializationOrder

private theorem isField_stalk_of_zero_tangent (X : Scheme.{u}) [IsLocallyNoetherian X]
    (x : X) (h : Subsingleton (TauCeti.AlgebraicGeometry.ZariskiTangentSpace X x)) :
    IsField (X.presheaf.stalk x) := by
  let k := IsLocalRing.ResidueField (X.presheaf.stalk x)
  let C := TauCeti.AlgebraicGeometry.ZariskiCotangentSpace X x
  let : Subsingleton (Module.Dual k C) := h
  apply IsLocalRing.subsingleton_cotangentSpace_iff.mp
  apply (Module.finrank_zero_iff (R := k) (M := C)).mp
  rw [← Subspace.dual_finrank_eq]
  exact Module.finrank_eq_zero_of_subsingleton k (Module.Dual k C)

private theorem closed_points_of_field_stalks (X : Scheme.{u}) [JacobsonSpace X]
    (h : ∀ x ∈ closedPoints X, IsField (X.presheaf.stalk x)) (x : X) :
    x ∈ closedPoints X := by
  have hx : (closure ({x} : Set X)).Nonempty := ⟨x, subset_closure (Set.mem_singleton x)⟩
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hx isClosed_closure.isLocallyClosed
  have hxy : x ∈ Set.range (X.fromSpecStalk y) :=
    Scheme.range_fromSpecStalk.symm ▸ specializes_iff_mem_closure.mpr hy
  obtain ⟨p, hp⟩ := hxy
  let U : Unique (PrimeSpectrum (X.presheaf.stalk y)) :=
    @PrimeSpectrum.instUnique _ (h y hyc).toField
  have hpy : p = IsLocalRing.closedPoint _ := (U.uniq p).trans (U.uniq _).symm
  rwa [← hp, hpy, Scheme.fromSpecStalk_closedPoint]

/-- A proper scheme over a field whose tangent spaces vanish at all closed points
is finite and reduced. The local field criterion is Nakayama's lemma for the cotangent space. -/
theorem proper_finite_reduced_of_zero_tangent (K : Type u) [Field K] (X : Scheme.{u})
    (f : X ⟶ Spec (.of K)) [IsProper f]
    (h : ∀ x ∈ closedPoints X, Subsingleton (TauCeti.AlgebraicGeometry.ZariskiTangentSpace X x)) :
    IsFinite f ∧ IsReduced X := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hc (x : X) (hx : x ∈ closedPoints X) : IsField (X.presheaf.stalk x) :=
    isField_stalk_of_zero_tangent X x (h x hx)
  have hfield (x : X) : IsField (X.presheaf.stalk x) :=
    hc x (closed_points_of_field_stalks X hc x)
  have hdim : topologicalKrullDim X ≤ 0 := by
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X)), Order.krullDim_eq_iSup_coheight]
    exact iSup_le fun x =>
      ((ringKrullDim_stalk_eq_coheight x).symm.trans
        (ringKrullDim_eq_zero_of_isField (hfield x))).le
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  let : IsArtinianScheme X :=
    { toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  have hreduced (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    let : Field (X.presheaf.stalk x) := (hfield x).toField
    infer_instance
  let : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := hreduced
  exact ⟨IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩,
    isReduced_of_isReduced_stalk X⟩

end Counting
