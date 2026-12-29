import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Reading back an affine space map from global coordinate functions -/

namespace Counting

open AlgebraicGeometry CategoryTheory
universe u
variable {R : Type u} [CommRing R] {σ : Type}
variable {U : Scheme.{u}}

/-- A map from affine space whose coordinate functions extend to the target
admits a retraction over the coefficient base. -/
theorem affine_space_retract_from_sections
    (f : Spec (.of (MvPolynomial σ R)) ⟶ U) (b : U ⟶ Spec (.of R))
    (hbase : f ≫ b = Spec.map (CommRingCat.ofHom MvPolynomial.C))
    (x : σ → Γ(U, ⊤))
    (hx : ∀ i, (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial σ R))).hom
      (f.appTop (x i)) = MvPolynomial.X i) :
    ∃ r : U ⟶ Spec (.of (MvPolynomial σ R)),
      r ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = b ∧ f ≫ r = 𝟙 _ := by
  let P := CommRingCat.of (MvPolynomial σ R)
  let k : CommRingCat.of R ⟶ P := CommRingCat.ofHom MvPolynomial.C
  let j : CommRingCat.of R ⟶ Γ(U, ⊤) := (Scheme.ΓSpecIso _).inv ≫ b.appTop
  let ev : P ⟶ Γ(U, ⊤) := CommRingCat.ofHom (MvPolynomial.eval₂Hom j.hom x)
  let r : U ⟶ Spec P := U.toSpecΓ ≫ Spec.map ev
  have hk : k ≫ ev = j := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have hj : j ≫ f.appTop ≫ (Scheme.ΓSpecIso P).hom = k := by
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ b.appTop) ≫
      f.appTop ≫ (Scheme.ΓSpecIso P).hom = k
    rw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, hbase, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  have he : ev ≫ f.appTop ≫ (Scheme.ΓSpecIso P).hom = 𝟙 P := by
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change (Scheme.ΓSpecIso P).hom (f.appTop (MvPolynomial.eval₂Hom j.hom x (MvPolynomial.C a))) =
        MvPolynomial.C a
      rw [MvPolynomial.eval₂Hom_C]
      exact congr($hj a)
    · intro i
      change (Scheme.ΓSpecIso P).hom (f.appTop (MvPolynomial.eval₂Hom j.hom x (MvPolynomial.X i))) =
        MvPolynomial.X i
      rw [MvPolynomial.eval₂Hom_X']
      exact hx i
  refine ⟨r, ?_, ?_⟩
  · change (U.toSpecΓ ≫ Spec.map ev) ≫ Spec.map k = b
    rw [Category.assoc, ← Spec.map_comp, hk]
    change U.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ b.appTop) = b
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · change f ≫ U.toSpecΓ ≫ Spec.map ev = 𝟙 _
    rw [← Category.assoc, Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom, Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, Category.assoc, he, Spec.map_id]

end Counting
