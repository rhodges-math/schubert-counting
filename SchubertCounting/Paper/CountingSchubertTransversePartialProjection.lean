module

public import SchubertCounting.FlagVarieties.Flag.Proper
public import SchubertCounting.FlagVarieties.Schubert.Basic
public import SchubertCounting.SchubertIntersections.ForMathlib.ClosedPointImage

/-! # The scheme projection that retains prescribed ranks of a complete flag -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

private theorem selected_quotient_locallyOfFiniteType (d : ℕ) :
    LocallyOfFiniteType (selectedChartSchemeToSpec R n d) := by
  let _ : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType.{u})
    (f := selectedChartSchemeToSpec R n d) (selectedChartGlueData R n d).openCover).mpr
  intro a
  change LocallyOfFiniteType
    (selectedChartSchemeChart R n d a.down ≫ selectedChartSchemeToSpec R n d)
  rw [selectedChartSchemeChart_toSpec, selectedChartToSpec,
    HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap R (MvPolynomial (Fin d × Fin (n - d)) R)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

/-- The product over the base of the quotient Grassmannians at the retained ranks. -/
noncomputable def retainedQuotientProduct :
    {s : ℕ} → (Fin s → Fin (n + 1)) → Over (Spec (CommRingCat.of R))
  | 0, _ => Over.mk (𝟙 _)
  | s + 1, d =>
    let P := retainedQuotientProduct (fun i : Fin s => d i.castSucc)
    let q := selectedChartSchemeToSpec R n (n - (d (Fin.last s)).val)
    Over.mk (pullback.fst P.hom q ≫ P.hom)

private theorem retainedQuotientProduct_separated {s : ℕ} (d : Fin s → Fin (n + 1)) :
    IsSeparated (retainedQuotientProduct R n d).hom := by
  induction s with
  | zero => change IsSeparated (𝟙 (Spec (CommRingCat.of R))); infer_instance
  | succ s ih =>
    let P := retainedQuotientProduct R n (fun i : Fin s => d i.castSucc)
    let q := selectedChartSchemeToSpec R n (n - (d (Fin.last s)).val)
    change IsSeparated (pullback.fst P.hom q ≫ P.hom)
    let _ : IsSeparated P.hom := ih _
    let _ : IsSeparated q := inferInstanceAs
      (IsSeparated (selectedChartSchemeToSpec R n (n - (d (Fin.last s)).val)))
    infer_instance

private theorem retainedQuotientProd_locallyOfFiniteType {s : ℕ} (d : Fin s → Fin (n + 1)) :
    LocallyOfFiniteType (retainedQuotientProduct R n d).hom := by
  induction s with
  | zero => change LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of R))); infer_instance
  | succ s ih =>
    let P := retainedQuotientProduct R n (fun i : Fin s => d i.castSucc)
    let q := selectedChartSchemeToSpec R n (n - (d (Fin.last s)).val)
    change LocallyOfFiniteType (pullback.fst P.hom q ≫ P.hom)
    let _ : LocallyOfFiniteType P.hom := ih _
    let _ : LocallyOfFiniteType q := selected_quotient_locallyOfFiniteType R n _
    infer_instance

/-- The map of a complete flag to the product of its retained quotients. -/
noncomputable def completeToRetainedQuotient :
    {s : ℕ} → (d : Fin s → Fin (n + 1)) →
      Over.mk (FlagScheme.toSpec R n) ⟶ retainedQuotientProduct R n d
  | 0, _ => Over.homMk (FlagScheme.toSpec R n) (Category.comp_id _)
  | s + 1, d =>
    let P := retainedQuotientProduct R n (fun i : Fin s => d i.castSucc)
    let p := completeToRetainedQuotient (fun i : Fin s => d i.castSucc)
    let q := selectedChartSchemeToSpec R n (n - (d (Fin.last s)).val)
    let r := selectedFlagChartSchemeStep R n (d (Fin.last s))
    have h : p.left ≫ P.hom = r ≫ q :=
      p.w.trans (selectedFlagChartSchemeStep_toSpec R n (d (Fin.last s))).symm
    Over.homMk (pullback.lift p.left r h) (by
      change pullback.lift p.left r h ≫ pullback.fst P.hom q ≫ P.hom = FlagScheme.toSpec R n
      rw [pullback.lift_fst_assoc]
      exact p.w)

variable {n}

/-- The coordinate map from the retained quotient product to a single Grassmannian. -/
noncomputable def retainedQuotientStep :
    {s : ℕ} → (d : Fin s → Fin (n + 1)) → (i : Fin s) →
      (retainedQuotientProduct R n d).left ⟶ selectedChartScheme R n (n - (d i).val)
  | 0, _, i => i.elim0
  | s + 1, d, i =>
    Fin.lastCases
      (pullback.snd (retainedQuotientProduct R n (fun j : Fin s => d j.castSucc)).hom
        (selectedChartSchemeToSpec R n (n - (d (Fin.last s)).val)))
      (fun j => pullback.fst (retainedQuotientProduct R n (fun k : Fin s => d k.castSucc)).hom
        (selectedChartSchemeToSpec R n (n - (d (Fin.last s)).val)) ≫
          retainedQuotientStep (fun k : Fin s => d k.castSucc) j) i

/-- The quotient product projection recovers the corresponding step of the full flag. -/
theorem completeToRetainedQuotient_step {s : ℕ} (d : Fin s → Fin (n + 1)) (i : Fin s) :
    (completeToRetainedQuotient R n d).left ≫ retainedQuotientStep R d i =
      selectedFlagChartSchemeStep R n (d i) := by
  induction s with
  | zero => exact i.elim0
  | succ s ih =>
    let d₀ (k : Fin s) := d k.castSucc
    let P := retainedQuotientProduct R n d₀
    let p := (completeToRetainedQuotient R n d₀).left
    let q := selectedChartSchemeToSpec R n (n - (d (Fin.last s)).val)
    let r := selectedFlagChartSchemeStep R n (d (Fin.last s))
    have h : p ≫ P.hom = r ≫ q :=
      (completeToRetainedQuotient R n d₀).w.trans
        (selectedFlagChartSchemeStep_toSpec R n (d (Fin.last s))).symm
    induction i using Fin.lastCases with
    | last =>
      have e : retainedQuotientStep R d (Fin.last s) = pullback.snd P.hom q := by
        unfold retainedQuotientStep
        exact Fin.lastCases_last
      rw [e]
      change pullback.lift p r h ≫ pullback.snd P.hom q = r
      exact pullback.lift_snd p r h
    | cast i =>
      have e : retainedQuotientStep R d i.castSucc =
          pullback.fst P.hom q ≫ retainedQuotientStep R d₀ i := by
        conv_lhs => unfold retainedQuotientStep
        exact Fin.lastCases_castSucc i
      rw [e]
      change pullback.lift p r h ≫ pullback.fst P.hom q ≫ retainedQuotientStep R d₀ i =
        selectedFlagChartSchemeStep R n (d₀ i)
      rw [pullback.lift_fst_assoc]
      exact ih d₀ i

variable {s : ℕ}

/-- The partial flag scheme is the scheme-theoretic image of the retained quotient
map. This records the incidence scheme structure on the quotient product. -/
noncomputable def partialFlagScheme (d : Fin s → Fin (n + 1)) : Scheme.{u} :=
  (completeToRetainedQuotient R n d).left.image

/-- Forget the steps outside the retained rank sequence. -/
noncomputable def completeToPartialFlag (d : Fin s → Fin (n + 1)) :
    FlagScheme R n ⟶ partialFlagScheme R d :=
  (completeToRetainedQuotient R n d).left.toImage

/-- The structure morphism of the partial flag scheme to its coefficient ring. -/
noncomputable def partialFlagToSpec (d : Fin s → Fin (n + 1)) :
    partialFlagScheme R d ⟶ Spec (CommRingCat.of R) :=
  (completeToRetainedQuotient R n d).left.imageι ≫ (retainedQuotientProduct R n d).hom

/-- The partial flag projection preserves the coefficient-base morphism. -/
@[reassoc]
theorem completeToPartialFlag_toSpec (d : Fin s → Fin (n + 1)) :
    completeToPartialFlag R d ≫ partialFlagToSpec R d = FlagScheme.toSpec R n := by
  let f : FlagScheme R n ⟶ (retainedQuotientProduct R n d).left :=
    (completeToRetainedQuotient R n d).left
  change f.toImage ≫ f.imageι ≫ (retainedQuotientProduct R n d).hom = _
  rw [Scheme.Hom.toImage_imageι_assoc]
  exact (completeToRetainedQuotient R n d).w

/-- The step morphisms of the partial flag scheme read the retained quotients. -/
noncomputable def partialFlagStep (d : Fin s → Fin (n + 1)) (i : Fin s) :
    partialFlagScheme R d ⟶ selectedChartScheme R n (n - (d i).val) :=
  (completeToRetainedQuotient R n d).left.imageι ≫ retainedQuotientStep R d i

/-- The partial flag projection agrees with the given full flag at every retained step. -/
@[reassoc]
theorem completeToPartialFlag_step (d : Fin s → Fin (n + 1)) (i : Fin s) :
    completeToPartialFlag R d ≫ partialFlagStep R d i = selectedFlagChartSchemeStep R n (d i) := by
  let f : FlagScheme R n ⟶ (retainedQuotientProduct R n d).left :=
    (completeToRetainedQuotient R n d).left
  change f.toImage ≫ f.imageι ≫ retainedQuotientStep R d i = _
  rw [Scheme.Hom.toImage_imageι_assoc]
  exact completeToRetainedQuotient_step R d i

/-- The projection from complete to partial flags is proper. -/
instance completeToPartialFlag_isProper (d : Fin s → Fin (n + 1)) :
    IsProper (completeToPartialFlag R d) := by
  let _ : IsSeparated (partialFlagToSpec R d) := by
    let f : FlagScheme R n ⟶ (retainedQuotientProduct R n d).left :=
      (completeToRetainedQuotient R n d).left
    change IsSeparated (f.imageι ≫ (retainedQuotientProduct R n d).hom)
    let _ : IsSeparated (retainedQuotientProduct R n d).hom :=
      retainedQuotientProduct_separated R n d
    infer_instance
  let _ : IsProper (completeToPartialFlag R d ≫ partialFlagToSpec R d) := by
    rw [completeToPartialFlag_toSpec]
    infer_instance
  exact IsProper.of_comp _ (partialFlagToSpec R d)

private theorem completeToRetainedQuotient_isProper (d : Fin s → Fin (n + 1)) :
    IsProper (completeToRetainedQuotient R n d).left := by
  let _ := retainedQuotientProduct_separated R n d
  let _ : IsProper ((completeToRetainedQuotient R n d).left ≫
      (retainedQuotientProduct R n d).hom) := by
    rw [(completeToRetainedQuotient R n d).w]
    exact FlagScheme.isProper_toSpec R n
  exact IsProper.of_comp _ (retainedQuotientProduct R n d).hom

/-- The projection from complete to partial flags is surjective. -/
instance completeToPartialFlag_surjective (d : Fin s → Fin (n + 1)) :
    Surjective (completeToPartialFlag R d) := by
  let _ := completeToRetainedQuotient_isProper R d
  exact inferInstanceAs (Surjective (completeToRetainedQuotient R n d).left.toImage)

/-- The partial flag scheme is proper over the base. -/
instance partialFlagToSpec_isProper (d : Fin s → Fin (n + 1)) :
    IsProper (partialFlagToSpec R d) := by
  let _ := retainedQuotientProduct_separated R n d
  let _ := retainedQuotientProd_locallyOfFiniteType R n d
  let _ : UniversallyClosed (completeToPartialFlag R d ≫ partialFlagToSpec R d) := by
    rw [completeToPartialFlag_toSpec]
    infer_instance
  let _ : UniversallyClosed (partialFlagToSpec R d) :=
    UniversallyClosed.of_comp_surjective (completeToPartialFlag R d) (partialFlagToSpec R d)
  let f : FlagScheme R n ⟶ (retainedQuotientProduct R n d).left :=
    (completeToRetainedQuotient R n d).left
  let _ : IsSeparated (partialFlagToSpec R d) := by
    change IsSeparated (f.imageι ≫ (retainedQuotientProduct R n d).hom)
    infer_instance
  let _ : LocallyOfFiniteType (partialFlagToSpec R d) := by
    change LocallyOfFiniteType (f.imageι ≫ (retainedQuotientProduct R n d).hom)
    infer_instance
  exact {}

end Counting
