module

public import SchubertCounting.GroupActions.Varieties.PointDifferentials
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Cotangent duality at an algebra point

For a ground-ring valued algebra point, its kernel modulo its square is dual to the
module of derivations at that point. The construction uses the displacement from the
point value and therefore applies to arbitrary points of an affine scheme.
-/

@[expose] public section

namespace GroupActions

noncomputable section

universe u v w

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- The kernel of a ground-ring valued algebra point. -/
abbrev pointIdeal (g : A →ₐ[R] R) := RingHom.ker g.toRingHom

/-- The displacement from the scalar selected by an algebra point. -/
def pointDisplacement (g : A →ₐ[R] R) : A →ₗ[R] A where
  toFun a := a - algebraMap R A (g a)
  map_add' a b := by simp only [map_add]; abel
  map_smul' r a := by simp [Algebra.smul_def]; ring

/-- The point displacement, regarded as an element of the point ideal. -/
def pointIdealProjection (g : A →ₐ[R] R) : A →ₗ[R] pointIdeal g where
  toFun a := ⟨pointDisplacement g a, by simp [pointDisplacement, pointIdeal]⟩
  map_add' a b := Subtype.ext ((pointDisplacement g).map_add a b)
  map_smul' r a := Subtype.ext ((pointDisplacement g).map_smul r a)

/-- The first-order displacement from the value of an algebra point. -/
def pointCotangentClass (g : A →ₐ[R] R) : A →ₗ[R] (pointIdeal g).Cotangent :=
  ((pointIdeal g).toCotangent.restrictScalars R).comp (pointIdealProjection g)

/-- The cotangent class is represented by the displacement from the point value. -/
@[simp]
theorem pointCotangentClass_apply (g : A →ₐ[R] R) (a : A) :
    pointCotangentClass g a =
      Ideal.toCotangent (pointIdeal g) ⟨a - algebraMap R A (g a), by simp⟩ := rfl

/-- On the point ideal, displacement is the usual quotient class. -/
theorem pointCotangentClass_ideal (g : A →ₐ[R] R) (a : pointIdeal g) :
    pointCotangentClass g a = Ideal.toCotangent (pointIdeal g) a := by
  rw [pointCotangentClass_apply]
  apply congrArg (Ideal.toCotangent (pointIdeal g))
  ext
  have ha : g a = 0 := a.2
  simp only [ha, map_zero, sub_zero]

/-- First-order displacement satisfies the Leibniz identity at the chosen point. -/
theorem pointCotangentClass_mul (g : A →ₐ[R] R) (a b : A) :
    pointCotangentClass g (a * b) =
      g a • pointCotangentClass g b + g b • pointCotangentClass g a := by
  rw [pointCotangentClass_apply, pointCotangentClass_apply, pointCotangentClass_apply]
  apply (pointIdeal g).toCotangent_eq.mpr
  rw [pow_two]
  let x : pointIdeal g := ⟨a - algebraMap R A (g a), by simp⟩
  let y : pointIdeal g := ⟨b - algebraMap R A (g b), by simp⟩
  have hxy : (x : A) * (y : A) ∈ pointIdeal g * pointIdeal g :=
    Ideal.mul_mem_mul x.2 y.2
  convert hxy using 1
  change a * b - algebraMap R A (g (a * b)) -
    (g a • (b - algebraMap R A (g b)) + g b • (a - algebraMap R A (g a))) =
      (a - algebraMap R A (g a)) * (b - algebraMap R A (g b))
  simp only [Algebra.smul_def, map_mul]
  ring

/-- A functional on the point cotangent space determines a derivation at the point. -/
def pointCotangentDerivation (g : A →ₐ[R] R)
    (φ : Module.Dual R (pointIdeal g).Cotangent) : Derivation R A (PointAlgebra g) :=
  Derivation.mk'
    ((PointAlgebra.algEquivSelf g).symm.toLinearMap.comp (φ.comp (pointCotangentClass g)))
    fun a b => by
      apply (PointAlgebra.algEquivSelf g).injective
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply,
        map_add, PointAlgebra.smul_apply]
      rw [pointCotangentClass_mul, map_add, map_smul, map_smul]
      simp

/-- Evaluation of the cotangent derivation is evaluation on first-order displacement. -/
@[simp]
theorem pointCotangentDerivation_apply (g : A →ₐ[R] R)
    (φ : Module.Dual R (pointIdeal g).Cotangent) (a : A) :
    PointAlgebra.algEquivSelf g (pointCotangentDerivation g φ a) =
      φ (pointCotangentClass g a) := rfl

/-- A point derivation factors through the cotangent quotient of the point ideal. -/
def pointDerivationCotangent (g : A →ₐ[R] R) (d : Derivation R A (PointAlgebra g)) :
    Module.Dual R (pointIdeal g).Cotangent :=
  Ideal.Cotangent.lift
    ((PointAlgebra.algEquivSelf g).toLinearMap.comp
      (d.toLinearMap.comp ((pointIdeal g).subtype.restrictScalars R)))
    fun x y => by
      change PointAlgebra.algEquivSelf g (d ((x : A) * (y : A))) = 0
      rw [d.leibniz, map_add, PointAlgebra.smul_apply, PointAlgebra.smul_apply]
      have hx : g x = 0 := x.2
      have hy : g y = 0 := y.2
      simp only [hx, hy, zero_mul, zero_add]

/-- The factored derivation evaluates a cotangent class on its representative. -/
@[simp]
theorem pointDerivationCotangent_toCotangent (g : A →ₐ[R] R)
    (d : Derivation R A (PointAlgebra g)) (a : pointIdeal g) :
    pointDerivationCotangent g d (Ideal.toCotangent (pointIdeal g) a) =
      PointAlgebra.algEquivSelf g (d a) := rfl

/-- Cotangent functionals are linearly equivalent to derivations at an algebra point. -/
def pointCotangentEquivDerivation (g : A →ₐ[R] R) :
    Module.Dual R (pointIdeal g).Cotangent ≃ₗ[R] Derivation R A (PointAlgebra g) where
  toFun := pointCotangentDerivation g
  invFun := pointDerivationCotangent g
  left_inv φ := by
    ext q
    obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective (pointIdeal g) q
    rw [pointDerivationCotangent_toCotangent, pointCotangentDerivation_apply,
      pointCotangentClass_ideal]
  right_inv d := by
    ext a
    apply (PointAlgebra.algEquivSelf g).injective
    rw [pointCotangentDerivation_apply, pointCotangentClass_apply,
      pointDerivationCotangent_toCotangent]
    simp only [map_sub, d.map_algebraMap, sub_zero]
  map_add' φ ψ := by
    ext a
    apply (PointAlgebra.algEquivSelf g).injective
    simp only [pointCotangentDerivation_apply, add_apply, map_add,
      LinearMap.add_apply]
  map_smul' r φ := by
    ext a
    apply (PointAlgebra.algEquivSelf g).injective
    simp only [pointCotangentDerivation_apply, smul_apply, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]

/-- Cotangent duality evaluates a derivation on first-order displacement. -/
@[simp]
theorem pointCotangentEquivDerivation_apply (g : A →ₐ[R] R)
    (φ : Module.Dual R (pointIdeal g).Cotangent) (a : A) :
    PointAlgebra.algEquivSelf g (pointCotangentEquivDerivation g φ a) =
      φ (pointCotangentClass g a) := rfl

variable {B : Type w} [CommRing B] [Algebra R B]

/-- An algebra map induces a linear map on cotangent spaces at corresponding points. -/
def pointCotangentMap (f : A →ₐ[R] B) (g : B →ₐ[R] R) :
    (pointIdeal (g.comp f)).Cotangent →ₗ[R] (pointIdeal g).Cotangent :=
  Ideal.mapCotangent _ _ f (fun _ ha => ha)

/-- The map on point cotangent spaces preserves first-order displacement. -/
theorem pointCotangentMap_class (f : A →ₐ[R] B) (g : B →ₐ[R] R) (a : A) :
    pointCotangentMap f g (pointCotangentClass (g.comp f) a) =
      pointCotangentClass g (f a) := by
  rw [pointCotangentClass_apply, pointCotangentClass_apply]
  change Ideal.toCotangent (pointIdeal g) _ = Ideal.toCotangent (pointIdeal g) _
  apply congrArg (Ideal.toCotangent (pointIdeal g))
  apply Subtype.ext
  change f (a - algebraMap R A (g (f a))) = f a - algebraMap R B (g (f a))
  rw [map_sub, f.commutes]

/-- Cotangent duality identifies the dual cotangent map with precomposition of derivations. -/
theorem pointCotangentEquivDerivation_comp (f : A →ₐ[R] B) (g : B →ₐ[R] R)
    (φ : Module.Dual R (pointIdeal g).Cotangent) :
    pointCotangentEquivDerivation (g.comp f) ((pointCotangentMap f g).dualMap φ) =
      pointDerivationPrecomp f g (pointCotangentEquivDerivation g φ) := by
  ext a
  apply (PointAlgebra.algEquivSelf (g.comp f)).injective
  change φ (pointCotangentMap f g (pointCotangentClass (g.comp f) a)) =
    φ (pointCotangentClass g (f a))
  rw [pointCotangentMap_class]

/-- A local algebra map induces a ground-ring linear map on cotangent spaces. -/
def localCotangentMap [IsLocalRing A] [IsLocalRing B] (f : A →ₐ[R] B)
    [IsLocalHom f.toRingHom] :
    IsLocalRing.CotangentSpace A →ₗ[R] IsLocalRing.CotangentSpace B :=
  Ideal.mapCotangent _ _ f (le_of_eq (IsLocalRing.maximalIdeal_comap f.toRingHom).symm)

section Local

variable {K S T : Type*} [Field K] [CommRing S] [CommRing T]
  [Algebra K S] [Algebra K T] [IsLocalRing S] [IsLocalRing T]

/-- A ground-field valued point of a local algebra has the maximal ideal as kernel. -/
theorem localPoint_ideal (g : S →ₐ[K] K) :
    pointIdeal g = IsLocalRing.maximalIdeal S :=
  IsLocalRing.ker_eq_maximalIdeal g.toRingHom
    (fun c => ⟨algebraMap K S c, g.commutes c⟩)

/-- The point-kernel cotangent quotient identifies with the local cotangent space. -/
def localPointCotangentEquiv (g : S →ₐ[K] K) :
    (pointIdeal g).Cotangent ≃ₗ[K] IsLocalRing.CotangentSpace S :=
  (Ideal.Cotangent.equivOfEq _ _ (localPoint_ideal g)).restrictScalars K

/-- A functional on the local cotangent space is a point derivation. -/
def localTangentEquivDerivation (g : S →ₐ[K] K) :
    Module.Dual K (IsLocalRing.CotangentSpace S) ≃ₗ[K] Derivation K S (PointAlgebra g) :=
  (localPointCotangentEquiv g).dualMap.trans (pointCotangentEquivDerivation g)

/-- Cotangent quotient comparison commutes with a local algebra morphism. -/
theorem localPointCotangentEquiv_map (f : S →ₐ[K] T) [IsLocalHom f.toRingHom]
    (g : T →ₐ[K] K) (q : (pointIdeal (g.comp f)).Cotangent) :
    localCotangentMap f (localPointCotangentEquiv (g.comp f) q) =
      localPointCotangentEquiv g (pointCotangentMap f g q) := by
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ q
  rfl

/-- Cotangent duality sends the dual local cotangent map to point precomposition. -/
theorem localTangentEquivDerivation_comp (f : S →ₐ[K] T) [IsLocalHom f.toRingHom]
    (g : T →ₐ[K] K) (φ : Module.Dual K (IsLocalRing.CotangentSpace T)) :
    localTangentEquivDerivation (g.comp f) ((localCotangentMap f).dualMap φ) =
      pointDerivationPrecomp f g (localTangentEquivDerivation g φ) := by
  change pointCotangentEquivDerivation (g.comp f)
      ((localPointCotangentEquiv (g.comp f)).dualMap ((localCotangentMap f).dualMap φ)) =
    pointDerivationPrecomp f g
      (pointCotangentEquivDerivation g ((localPointCotangentEquiv g).dualMap φ))
  rw [← pointCotangentEquivDerivation_comp]
  congr 1
  ext q
  exact congrArg φ (localPointCotangentEquiv_map f g q)

/-- Formal smoothness gives surjectivity on tangent spaces at a field-valued point. -/
theorem localCotangentMap_dual_surjective (f : S →ₐ[K] T) [IsLocalHom f.toRingHom]
    (g : T →ₐ[K] K) (hf : f.toRingHom.FormallySmooth) :
    Function.Surjective (localCotangentMap f).dualMap := by
  intro φ
  obtain ⟨d, hd⟩ := pointPrecomp_surjective_of_smooth f g hf
    (localTangentEquivDerivation (g.comp f) φ)
  refine ⟨(localTangentEquivDerivation g).symm d, ?_⟩
  apply (localTangentEquivDerivation (g.comp f)).injective
  rw [localTangentEquivDerivation_comp, LinearEquiv.apply_symm_apply, hd]

end Local

end

end GroupActions
