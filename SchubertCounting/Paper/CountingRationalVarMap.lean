module

public import SchubertCounting.Paper.CountingCyclicFixedField

/-! # Change of coefficient field for rational functions and cyclic rotations -/

@[expose] public section

namespace Counting

variable {k K L : Type*} [Field k] [Field K] [Field L]

/-- Extend a coefficient embedding to the rational function field with the same variables. -/
noncomputable def rationalVarMap (f : k →+* K) (ι : Type*) :
    RationalVarField k ι →+* RationalVarField K ι :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial ι K) (RationalVarField K ι)).comp
    (MvPolynomial.map f))
    ((IsFractionRing.injective (MvPolynomial ι K) (RationalVarField K ι)).comp
      (MvPolynomial.map_injective f f.injective))

/-- On polynomials, the induced map of rational function fields maps the coefficients. -/
@[simp] theorem rationalVarMap_polynomial (f : k →+* K) {ι : Type*} (p : MvPolynomial ι k) :
    rationalVarMap f ι (algebraMap (MvPolynomial ι k) (RationalVarField k ι) p) =
      algebraMap (MvPolynomial ι K) (RationalVarField K ι) (p.map f) :=
  IsFractionRing.lift_algebraMap _ p

/-- The identity of `k` induces the identity of the rational function field. -/
@[simp] theorem rationalVarMap_id (ι : Type*) :
    rationalVarMap (RingHom.id k) ι = RingHom.id (RationalVarField k ι) := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial ι k)
  intro p
  simp [MvPolynomial.map_id]

/-- The map induced by a composite is the composite of the induced maps. -/
theorem rationalVarMap_comp (f : k →+* K) (g : K →+* L) (ι : Type*) :
    rationalVarMap (g.comp f) ι = (rationalVarMap g ι).comp (rationalVarMap f ι) := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial ι k)
  intro p
  simp [MvPolynomial.map_map]

/-- Constant coefficients are sent by the original field map. -/
@[simp] theorem rationalVarMap_const (f : k →+* K) (ι : Type*) (x : k) :
    rationalVarMap f ι (algebraMap k (RationalVarField k ι) x) =
      algebraMap K (RationalVarField K ι) (f x) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial ι k) (RationalVarField k ι),
    IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (RationalVarField K ι)]
  simp only [MvPolynomial.algebraMap_eq, rationalVarMap_polynomial, MvPolynomial.map_C]

/-- Changing coefficients commutes with all permutations of the rational variables. -/
theorem rationalVarMap_perm (f : k →+* K) {ι : Type*} (e : Equiv.Perm ι)
    (p : RationalVarField k ι) :
    rationalVarMap f ι (rationalVarPerm k ι e p) =
      rationalVarPerm K ι e (rationalVarMap f ι p) := by
  have h : (rationalVarMap f ι).comp (rationalVarPerm k ι e).toRingHom =
      (rationalVarPerm K ι e).toRingHom.comp (rationalVarMap f ι) := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial ι k)
    intro x
    simp [MvPolynomial.map_rename]
  exact RingHom.congr_fun h p

/-- The fixed-field presentation does not change rotation compatibility. -/
theorem rationalVarMap_fixedRotation (f : k →+* K) (m : ℕ) (p : RationalVarField k (Fin (m + 1))) :
    rationalVarMap f _ (rationalFixedRotation k m p) =
      rationalFixedRotation K m (rationalVarMap f _ p) :=
  rationalVarMap_perm f (finRotate (m + 1)) p

/-- The induced map commutes with the inverse of the fixed rotation. -/
theorem rationalVarMap_fixedRotation_symm (f : k →+* K) (m : ℕ)
    (p : RationalVarField k (Fin (m + 1))) :
    rationalVarMap f _ ((rationalFixedRotation k m).symm p) =
      (rationalFixedRotation K m).symm (rationalVarMap f _ p) := by
  apply (rationalFixedRotation K m).injective
  rw [AlgEquiv.apply_symm_apply, ← rationalVarMap_fixedRotation, AlgEquiv.apply_symm_apply]

end Counting
