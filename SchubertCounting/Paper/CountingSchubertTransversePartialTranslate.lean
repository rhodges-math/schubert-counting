module

public import SchubertCounting.FlagVarieties.Foundations.Schemes.SelectedMatrixAction
public import SchubertCounting.FlagVarieties.Foundations.Schemes.ConstantMatrixSheafAffine
public import SchubertCounting.FlagVarieties.Foundations.Schemes.UniversalAffineQuotientComparison

/-! # Constant translations of affine Grassmannian quotient points -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties.Foundations
open FlagVarieties.Foundations.QuotientCharts
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {n d : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)

private noncomputable def quotientTransportSheafIso (P : Module.Grassmannian A (Fin n → A) d)
    (e : (Fin n → A) ≃ₗ[A] (Fin n → A)) :
    coordinateQuotientSheaf (.of A) P ≅ coordinateQuotientSheaf (.of A)
      (grassmannianTransport P e) :=
  (tilde.functor (.of A)).mapIso (Submodule.Quotient.equiv P.toSubmodule _ e rfl).toModuleIso

private theorem quotientTransportSheafIso_source (P : Module.Grassmannian A (Fin n → A) d)
    (L : Mat A) (hL : IsUnit L) :
    (constantMatrixSpecIso A L hL).hom ≫
      coordinateQuotientSheafMap (.of A)
        (grassmannianTransport P (L.toLinearEquiv' hL.invertible)) =
    coordinateQuotientSheafMap (.of A) P ≫
      (quotientTransportSheafIso P (L.toLinearEquiv' hL.invertible)).hom := by
  let e := L.toLinearEquiv' hL.invertible
  let Q := grassmannianTransport P e
  let T := tilde.functor (CommRingCat.of A)
  let E : T.obj (ModuleCat.of A (Fin n → A)) ≅ coordinateFreeSheaf (Spec (CommRingCat.of A)) n :=
    coordinateTildeFreeIso (.of A) n
  let q := Submodule.Quotient.equiv P.toSubmodule Q.toSubmodule e rfl
  have he : ModuleCat.ofHom e.toLinearMap ≫ ModuleCat.ofHom Q.toSubmodule.mkQ =
      ModuleCat.ofHom P.toSubmodule.mkQ ≫ q.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  rw [ConstantMatrix.specIso_hom_eq_coordinateSheafMap, coordinateSheafMap]
  change (E.inv ≫ T.map (ModuleCat.ofHom e.toLinearMap) ≫ E.hom) ≫
      (E.inv ≫ T.map (ModuleCat.ofHom Q.toSubmodule.mkQ)) =
    (E.inv ≫ T.map (ModuleCat.ofHom P.toSubmodule.mkQ)) ≫ T.map q.toModuleIso.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← T.map_comp, ← T.map_comp, he]

/-- A constant matrix morphism sends an affine Grassmannian quotient kernel to
its usual linear transport after scalar extension. -/
theorem selected_matrix_action_point (L : Mat R) (hL : IsUnit L)
    (P : Module.Grassmannian A (Fin n → A) d) :
    selectedQuotientMorphism R P ≫ selectedMatrixAction R d L hL =
      selectedQuotientMorphism R (grassmannianTransport P
        ((L.map (algebraMap R A)).toLinearEquiv'
          (RingFlag.matrixBaseChange_isUnit L hL).invertible)) := by
  let F := selectedQuotientMorphism R P
  let g := selectedMatrixAction R d L hL
  let L' := L.map (algebraMap R A)
  let hL' : IsUnit L' := RingFlag.matrixBaseChange_isUnit L hL
  let e := L'.toLinearEquiv' hL'.invertible
  let Q := grassmannianTransport P e
  let G := selectedQuotientMorphism R Q
  let U := selectedUniversalQuotientSheaf R n d
  let q := selectedUniversalQuotient R n d
  let I := (Scheme.Modules.pullbackComp F g).app U
  let c := selectedMatrixActionTargetIso R d L hL
  let I₀ : (Scheme.Modules.pullback (F ≫ g)).obj U ≅ (Scheme.Modules.pullback F).obj U :=
    I.symm ≪≫ (Scheme.Modules.pullback F).mapIso c
  let I₁ := selectedUniversalAffineQuotientIso R A P
  let I₂ := quotientTransportSheafIso P e
  let I₃ := selectedUniversalAffineQuotientIso R A Q
  have hF : F ≫ selectedChartSchemeToSpec R n d = Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
    selectedQuotientMorphism_toSpec
  have hbase : (F ≫ g) ≫ selectedChartSchemeToSpec R n d = G ≫ selectedChartSchemeToSpec R n d := by
    rw [Category.assoc, show g ≫ selectedChartSchemeToSpec R n d =
      _ from selectedMatrixAction_toSpec R d L hL]
    exact hF.trans selectedQuotientMorphism_toSpec.symm
  have h₀ : coordinatePullbackQuotient (F ≫ g) q ≫ I₀.hom =
      (constantMatrixSpecIso A L' hL').inv ≫ coordinatePullbackQuotient F q := by
    have hcomp : coordinatePullbackQuotient (F ≫ g) q ≫ I.inv =
        coordinatePullbackQuotient F (coordinatePullbackQuotient g q) := by
      have hi : coordinatePullbackQuotient F (coordinatePullbackQuotient g q) ≫ I.hom =
          coordinatePullbackQuotient (F ≫ g) q := coordinatePullbackQuotient_comp_hom F g q
      rw [← hi, Category.assoc, I.hom_inv_id]
      exact Category.comp_id _
    have hcs : coordinatePullbackQuotient g q ≫ c.hom =
        (constantMatrixSheafIso R (selectedChartSchemeToSpec R n d) L hL).inv ≫ q :=
      selectedMatrixActionTargetIso_source R d L hL
    have hIso : constantMatrixSheafIso R
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) L hL = constantMatrixSpecIso A L' hL' := by
      apply Iso.ext
      exact constantMatrixSheafIso_specMap_hom R L hL A
    change coordinatePullbackQuotient (F ≫ g) q ≫
      I.inv ≫ (Scheme.Modules.pullback F).map c.hom = _
    rw [← Category.assoc, hcomp, coordinatePullbackQuotient_mapIso F _ _ c hcs,
      coordinatePullbackQuotient.matrix_inv, hF, hIso]
  have h₁ : coordinatePullbackQuotient F q ≫ I₁.hom = coordinateQuotientSheafMap (.of A) P :=
    SelectedUniversal.affineQuotientIso_source R A P
  have h₂ : (constantMatrixSpecIso A L' hL').inv ≫
      coordinateQuotientSheafMap (.of A) P ≫ I₂.hom = coordinateQuotientSheafMap (.of A) Q := by
    rw [← quotientTransportSheafIso_source P L' hL', Iso.inv_hom_id_assoc]
  have h₃ : coordinatePullbackQuotient G q ≫ I₃.hom = coordinateQuotientSheafMap (.of A) Q :=
    SelectedUniversal.affineQuotientIso_source R A Q
  change F ≫ g = G
  apply selectedUniversalMorphism_unique R _ _ hbase (I₀ ≪≫ I₁ ≪≫ I₂ ≪≫ I₃.symm)
  change coordinatePullbackQuotient (F ≫ g) q ≫ I₀.hom ≫ I₁.hom ≫ I₂.hom ≫ I₃.inv =
    coordinatePullbackQuotient G q
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h₀]
  simp only [Category.assoc]
  rw [← Category.assoc (coordinatePullbackQuotient F q) I₁.hom, h₁]
  let m := (constantMatrixSpecIso A L' hL').inv
  let qP := coordinateQuotientSheafMap (CommRingCat.of A) P
  change (m ≫ qP) ≫ I₂.hom ≫ I₃.inv = _
  rw [← Category.assoc (m ≫ qP), Category.assoc m qP, h₂, ← h₃,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Counting
