module

public import SchubertCounting.Paper.CountingResidueIsolatedRegular

/-! # Local rings of a base-changed coordinate ring at its field points

Let `B = R[X₁, …, X_d]/(f₁, …, f_d)` for a commutative ring `R`, let `p` be a prime of `B`, and
let `K` be a field that is an `R`-algebra. A `K`-point `χ` of `K ⊗[R] B_p` has the coordinates
`y_i = χ(1 ⊗ X_i)`, a common zero of the equations with coefficients mapped to `K`. The local
ring of `K ⊗[R] B_p` at the kernel of `χ` is isomorphic to the local ring of `K[X]/(f)` at `y`,
so the two have the same dimension over `K`.
-/

@[expose] public section

namespace Counting

open MvPolynomial TensorProduct IsLocalRing

attribute [local instance] RingHom.ker_isPrime

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {d : ℕ}
local notation "σ" => Fin d

variable (K) in
/-- The `i`-th equation of a polynomial system over `R`, with coefficients mapped to `K`. -/
noncomputable def polynomialSystemBaseChange (f : σ → MvPolynomial σ R) (i : σ) :
    MvPolynomial σ K :=
  MvPolynomial.map (algebraMap R K) (f i)

private theorem mem_ofList_ofFn {A : Type*} [CommRing A] (f : σ → A) (i : σ) :
    f i ∈ Ideal.ofList (List.ofFn f) := by
  apply Ideal.subset_span
  change f i ∈ List.ofFn f
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- The images of the variables under an `R`-algebra map from `R[X]/(f)` to a `K`-algebra are a
common zero of the equations over `K`. -/
theorem aeval_baseChange_coords {S : Type*} [CommRing S] [Algebra R S] [Algebra K S]
    [IsScalarTower R K S] (f : σ → MvPolynomial σ R)
    (g : (MvPolynomial σ R ⧸ Ideal.ofList (List.ofFn f)) →ₐ[R] S) (i : σ) :
    aeval (fun j => g (Ideal.Quotient.mk _ (X j))) (polynomialSystemBaseChange K f i) = 0 := by
  have h : aeval (fun j => g (Ideal.Quotient.mk _ (X j))) =
      g.comp (Ideal.Quotient.mkₐ R (Ideal.ofList (List.ofFn f))) :=
    MvPolynomial.algHom_ext fun j => by rw [aeval_X]; rfl
  rw [polynomialSystemBaseChange, aeval_map_algebraMap, h, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_ofList_ofFn f i), map_zero]

variable (f : Fin d → MvPolynomial (Fin d) R)
local notation "IR" => Ideal.ofList (List.ofFn f)
local notation "IK" => Ideal.ofList (List.ofFn (polynomialSystemBaseChange K f))
local notation "B" => MvPolynomial σ R ⧸ IR
local notation "KX" => MvPolynomial σ K ⧸ IK

/-- The coordinates `(χ(1 ⊗ X_i))_i` of a `K`-point `χ` of `K ⊗[R] B_p`. -/
noncomputable def genericPointCoords (p : Ideal B) [p.IsPrime]
    (χ : K ⊗[R] Localization.AtPrime p →ₐ[K] K) (i : σ) : K :=
  χ (1 ⊗ₜ algebraMap B (Localization.AtPrime p) (Ideal.Quotient.mk IR (X i)))

/-- The coordinates of a `K`-point of `K ⊗[R] B_p` are a common zero of the equations
over `K`. -/
theorem genericPointCoords_zero (p : Ideal B) [p.IsPrime]
    (χ : K ⊗[R] Localization.AtPrime p →ₐ[K] K) (i : σ) :
    aeval (genericPointCoords f p χ) (polynomialSystemBaseChange K f i) = 0 :=
  aeval_baseChange_coords f ((χ.restrictScalars R).comp (Algebra.TensorProduct.includeRight.comp
    (IsScalarTower.toAlgHom R B (Localization.AtPrime p)))) i

/-- The classes of the variables in `K[X]/(f)` are a common zero of the equations over `R`. -/
theorem quotient_coords_zero (i : σ) :
    aeval (fun j => Ideal.Quotient.mk IK (X j)) (f i) = 0 := by
  have h : aeval (fun j => Ideal.Quotient.mk IK (X j)) =
      Ideal.Quotient.mkₐ K (Ideal.ofList (List.ofFn (polynomialSystemBaseChange K f))) :=
    MvPolynomial.algHom_ext fun j => by rw [aeval_X]; rfl
  have h2 : aeval (fun j => Ideal.Quotient.mk IK (X j)) (polynomialSystemBaseChange K f i) =
      0 := by
    rw [h, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_ofList_ofFn (polynomialSystemBaseChange K f) i)]
  rwa [polynomialSystemBaseChange, aeval_map_algebraMap] at h2

/-- The map `B → K[X]/(f)` sending each variable to itself. -/
noncomputable def fromQuotient : B →ₐ[R] KX :=
  polynomialSystemPoint f (fun i => Ideal.Quotient.mk IK (X i)) (quotient_coords_zero f)

private theorem fromQuotient_mk (i : σ) :
    fromQuotient f (Ideal.Quotient.mk IR (X i)) = Ideal.Quotient.mk IK (X i) := by
  rw [fromQuotient, polynomialSystemPoint_mk, aeval_X]

variable (p : Ideal (MvPolynomial (Fin d) R ⧸ Ideal.ofList (List.ofFn f))) [p.IsPrime]
local notation "Bp" => Localization.AtPrime p
local notation "G" => K ⊗[R] Localization.AtPrime p

/-- The map `K[X]/(f) → K ⊗[R] B_p` sending each variable to `1 ⊗ X_i`. -/
noncomputable def toGeneric : KX →ₐ[K] G :=
  polynomialSystemPoint (polynomialSystemBaseChange K f)
    (fun j => (Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom R B Bp))
      (Ideal.Quotient.mk IR (X j)))
    (aeval_baseChange_coords f _)

private theorem toGeneric_mk (i : σ) :
    toGeneric f p (Ideal.Quotient.mk IK (X i)) =
      (1 : K) ⊗ₜ[R] algebraMap B Bp (Ideal.Quotient.mk IR (X i)) := by
  rw [toGeneric, polynomialSystemPoint_mk, aeval_X]
  rfl

variable (χ : K ⊗[R] Localization.AtPrime p →ₐ[K] K)
local notation "ev" => polynomialSystemPoint (polynomialSystemBaseChange K f)
  (genericPointCoords f p χ) (genericPointCoords_zero f p χ)
local notation "mPt" => PrimeSpectrum.asIdeal (polynomialSystemPointPrime
  (polynomialSystemBaseChange K f) (genericPointCoords f p χ) (genericPointCoords_zero f p χ))
local notation "Cm" => Localization.AtPrime mPt
local notation "GQ" => Localization.AtPrime (RingHom.ker χ.toRingHom)

private theorem point_comp_toGeneric : χ.comp (toGeneric f p) = ev := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    toGeneric_mk, polynomialSystemPoint_mk, aeval_X]
  rfl

private theorem point_comp_fromQuotient (b : B) :
    ev (fromQuotient f b) = χ (1 ⊗ₜ algebraMap B Bp b) := by
  have h : ((ev).restrictScalars R).comp (fromQuotient f) =
      ((χ.restrictScalars R).comp (Algebra.TensorProduct.includeRight.comp
        (IsScalarTower.toAlgHom R B Bp))) := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      AlgHom.restrictScalars_apply, fromQuotient_mk, polynomialSystemPoint_mk, aeval_X]
    rfl
  exact AlgHom.congr_fun h b

/-- An element of `B` outside `p` maps to a unit of the local ring of `K[X]/(f)` at `y`. -/
theorem fromQuotient_isUnit (b : p.primeCompl) :
    IsUnit (((IsScalarTower.toAlgHom R KX Cm).comp (fromQuotient f)) b) := by
  have hb : fromQuotient f b ∈ (mPt).primeCompl := by
    intro hm
    have hu : IsUnit (χ (Algebra.TensorProduct.includeRight (algebraMap B Bp b))) :=
      ((IsLocalization.map_units Bp b).map _).map χ
    have h0 : ev (fromQuotient f b) = 0 := RingHom.mem_ker.mp hm
    rw [point_comp_fromQuotient] at h0
    exact hu.ne_zero h0
  exact IsLocalization.map_units Cm ⟨_, hb⟩

/-- The map `B_p → K[X]/(f)` localized at `y`. -/
noncomputable def fromLocal : Bp →ₐ[R] Cm :=
  IsLocalization.liftAlgHom (M := p.primeCompl) (fromQuotient_isUnit f p χ)

private theorem fromLocal_algebraMap (b : B) :
    fromLocal f p χ (algebraMap B Bp b) = algebraMap KX Cm (fromQuotient f b) := by
  rw [fromLocal, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- The map `K ⊗[R] B_p → K[X]/(f)` localized at `y`. -/
noncomputable def genericToLocal : G →ₐ[K] Cm :=
  AlgHom.liftEquiv R K Bp Cm (fromLocal f p χ)

private theorem genericToLocal_tmul (a : Bp) :
    genericToLocal f p χ (1 ⊗ₜ a) = fromLocal f p χ a := by
  rw [genericToLocal, AlgHom.liftEquiv_tmul, one_smul]

/-- Evaluation at `y` on the local ring of `K[X]/(f)` at `y`. -/
private noncomputable def residueAt : Cm →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := (mPt).primeCompl) (f := ev)
    (fun s => isUnit_iff_ne_zero.mpr fun h => s.property (RingHom.mem_ker.mpr h))

private theorem residueAt_algebraMap (s : KX) :
    residueAt f p χ (algebraMap KX Cm s) = ev s := by
  rw [residueAt, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

private theorem residueAt_comp_genericToLocal :
    (residueAt f p χ).comp (genericToLocal f p χ) = χ := by
  apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
  apply IsLocalization.algHom_ext p.primeCompl
  apply AlgHom.ext
  intro b
  change residueAt f p χ (genericToLocal f p χ (1 ⊗ₜ algebraMap B Bp b)) =
    χ (1 ⊗ₜ algebraMap B Bp b)
  rw [genericToLocal_tmul, fromLocal_algebraMap, residueAt_algebraMap, point_comp_fromQuotient]

/-- An element of `K ⊗[R] B_p` outside `ker χ` maps to a unit of the local ring of `K[X]/(f)`
at `y`. -/
theorem genericToLocal_isUnit (u : (RingHom.ker χ.toRingHom).primeCompl) :
    IsUnit (genericToLocal f p χ u) := by
  have hSurj : Function.Surjective (residueAt f p χ) :=
    fun c => ⟨algebraMap K Cm c, (residueAt f p χ).commutes c⟩
  have hMax : RingHom.ker (residueAt f p χ).toRingHom = maximalIdeal Cm := by
    have hSurj' : Function.Surjective (residueAt f p χ).toRingHom := hSurj
    have hm := RingHom.ker_isMaximal_of_surjective (R := Cm) (K := K)
      (residueAt f p χ).toRingHom hSurj'
    exact IsLocalRing.eq_maximalIdeal hm
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← hMax, RingHom.mem_ker]
  change ¬ residueAt f p χ (genericToLocal f p χ u) = 0
  rw [← AlgHom.comp_apply, residueAt_comp_genericToLocal]
  exact fun h => u.property (RingHom.mem_ker.mpr h)

/-- The map from the local ring of `K ⊗[R] B_p` at `ker χ` to that of `K[X]/(f)` at `y`. -/
noncomputable def fromGenericLocal : GQ →ₐ[K] Cm :=
  IsLocalization.liftAlgHom (M := (RingHom.ker χ.toRingHom).primeCompl)
    (genericToLocal_isUnit f p χ)

private theorem fromGenericLocal_algebraMap (u : G) :
    fromGenericLocal f p χ (algebraMap G GQ u) = genericToLocal f p χ u := by
  rw [fromGenericLocal, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- An element of `K[X]/(f)` not vanishing at `y` maps to a unit of the local ring of
`K ⊗[R] B_p` at `ker χ`. -/
theorem toGeneric_isUnit (s : (mPt).primeCompl) :
    IsUnit (((IsScalarTower.toAlgHom K G GQ).comp (toGeneric f p)) s) := by
  have hs : toGeneric f p s ∈ (RingHom.ker χ.toRingHom).primeCompl := by
    intro hm
    apply s.property
    apply RingHom.mem_ker.mpr
    rw [← point_comp_toGeneric f p χ]
    change (χ.comp (toGeneric f p)) s = 0
    rw [AlgHom.comp_apply]
    exact RingHom.mem_ker.mp hm
  exact IsLocalization.map_units GQ ⟨_, hs⟩

/-- The map from the local ring of `K[X]/(f)` at `y` to that of `K ⊗[R] B_p` at `ker χ`. -/
noncomputable def toGenericLocal : Cm →ₐ[K] GQ :=
  IsLocalization.liftAlgHom (M := (mPt).primeCompl) (toGeneric_isUnit f p χ)

private theorem toGenericLocal_algebraMap (s : KX) :
    toGenericLocal f p χ (algebraMap KX Cm s) = algebraMap G GQ (toGeneric f p s) := by
  rw [toGenericLocal, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- `toGenericLocal` followed by `fromGenericLocal` is the identity of the local ring of `K[X]/(f)`
at `y`. -/
theorem fromGenericLocal_comp_toGenericLocal :
    (fromGenericLocal f p χ).comp (toGenericLocal f p χ) = AlgHom.id K Cm := by
  apply IsLocalization.algHom_ext (mPt).primeCompl
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change fromGenericLocal f p χ (toGenericLocal f p χ (algebraMap KX Cm
    (Ideal.Quotient.mk IK (X i)))) = algebraMap KX Cm (Ideal.Quotient.mk IK (X i))
  rw [toGenericLocal_algebraMap, fromGenericLocal_algebraMap, toGeneric_mk, genericToLocal_tmul,
    fromLocal_algebraMap, fromQuotient_mk]

/-- `fromGenericLocal` followed by `toGenericLocal` is the identity of the local ring of
`K ⊗[R] B_p` at `ker χ`. -/
theorem toGenericLocal_comp_fromGenericLocal :
    (toGenericLocal f p χ).comp (fromGenericLocal f p χ) = AlgHom.id K GQ := by
  apply IsLocalization.algHom_ext (RingHom.ker χ.toRingHom).primeCompl
  apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
  apply IsLocalization.algHom_ext p.primeCompl
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change toGenericLocal f p χ (fromGenericLocal f p χ (algebraMap G GQ
      (1 ⊗ₜ algebraMap B Bp (Ideal.Quotient.mk IR (X i))))) =
    algebraMap G GQ (1 ⊗ₜ algebraMap B Bp (Ideal.Quotient.mk IR (X i)))
  rw [fromGenericLocal_algebraMap, genericToLocal_tmul, fromLocal_algebraMap, fromQuotient_mk,
    toGenericLocal_algebraMap, toGeneric_mk]

/-- The local ring of `K ⊗[R] B_p` at the kernel of a `K`-point `χ` is isomorphic, as a
`K`-algebra, to the local ring of `K[X]/(f)` at the coordinates of `χ`. -/
noncomputable def genericLocalRingEquiv : GQ ≃ₐ[K] Cm :=
  AlgEquiv.ofAlgHom (fromGenericLocal f p χ) (toGenericLocal f p χ)
    (fromGenericLocal_comp_toGenericLocal f p χ) (toGenericLocal_comp_fromGenericLocal f p χ)

/-- The local ring of `K ⊗[R] B_p` at the kernel of a `K`-point has the dimension over `K` of
the local ring of `K[X]/(f)` at the coordinates of that point. -/
theorem finrank_genericLocalRing_eq :
    Module.finrank K GQ = Module.finrank K Cm :=
  (genericLocalRingEquiv f p χ).toLinearEquiv.finrank_eq

end Counting
