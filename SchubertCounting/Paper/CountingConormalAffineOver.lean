import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Global coordinate maps for morphisms to affine schemes over a field -/

namespace Counting

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u
variable (k : Type u) [CommRing k]

/-- An affine scheme with the structure morphism of its coefficient algebra. -/
abbrev affineSchemeOver (A : Type u) [CommRing A] [Algebra k A] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- The algebra on global sections given by the structure morphism. -/
@[instance_reducible] def overGlobalAlgebra (S : Over (Spec (CommRingCat.of k))) :
    Algebra k Γ(S.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ S.hom.appTop).hom.toAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
variable {S : Over (Spec (CommRingCat.of k))}

/-- A morphism to a relative spectrum gives a homomorphism into global sections. -/
def affineOverRead (f : S ⟶ affineSchemeOver k A) :
    let _ := overGlobalAlgebra k S
    A →ₐ[k] Γ(S.left, ⊤) := by
  let _ := overGlobalAlgebra k S
  let φ := (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.left.appTop
  refine ⟨φ.hom, fun x => ?_⟩
  have he : CommRingCat.ofHom (algebraMap k A) ≫ φ =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ S.hom.appTop := by
    change CommRingCat.ofHom (algebraMap k A) ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      f.left.appTop = _
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun h => (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ h.appTop) (Over.w f)
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) x

/-- A global algebra homomorphism determines a unique morphism to the relative spectrum. -/
def affineOverFromGlobal :
    let _ := overGlobalAlgebra k S
    (A →ₐ[k] Γ(S.left, ⊤)) → (S ⟶ affineSchemeOver k A) := by
  let _ := overGlobalAlgebra k S
  change (A →ₐ[k] Γ(S.left, ⊤)) → (S ⟶ affineSchemeOver k A)
  intro f
  let φ := CommRingCat.ofHom f.toRingHom
  let g := (ΓSpec.adjunction.homEquiv S.left (op (CommRingCat.of A))) φ.op
  have hg : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.appTop = φ :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ
  refine Over.homMk g (ext_to_Spec ?_)
  change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (g ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop = _
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, hg]
  exact CommRingCat.hom_ext (RingHom.ext f.commutes)

/-- Reading the morphism determined by a global homomorphism gives back the homomorphism. -/
theorem affineOverRead_fromGlobal :
    let _ := overGlobalAlgebra k S
    ∀ f : A →ₐ[k] Γ(S.left, ⊤), affineOverRead k (affineOverFromGlobal k f) = f := by
  let _ := overGlobalAlgebra k S
  change ∀ f : A →ₐ[k] Γ(S.left, ⊤), affineOverRead k (affineOverFromGlobal k f) = f
  intro f
  apply AlgHom.ext
  intro x
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom f.toRingHom))) x

/-- A morphism to a relative spectrum is determined by its homomorphism into global sections. -/
theorem affineOverRead_injective : Function.Injective (@affineOverRead k _ A _ _ S) := by
  intro f g he
  apply Over.OverMorphism.ext
  apply ext_to_Spec
  exact CommRingCat.hom_ext (RingHom.ext (fun x => DFunLike.congr_fun he x))

/-- The relative spectrum map of an algebra homomorphism. -/
def affineOverSpecMap (f : A →ₐ[k] B) : affineSchemeOver k B ⟶ affineSchemeOver k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes)))

/-- Reading commutes with composition by the spectrum of an algebra homomorphism. -/
theorem affineOverRead_comp_specMap (f : A →ₐ[k] B) (g : S ⟶ affineSchemeOver k B) :
    let _ := overGlobalAlgebra k S
    affineOverRead k (g ≫ affineOverSpecMap k f) = (affineOverRead k g).comp f := by
  let _ := overGlobalAlgebra k S
  apply AlgHom.ext
  intro x
  have he : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (g ≫ affineOverSpecMap k f).left.appTop =
      CommRingCat.ofHom f.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ g.left.appTop := by
    change (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (g.left ≫ Spec.map (CommRingCat.ofHom f.toRingHom)).appTop = _
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) x

end

end Counting
