module

public import SchubertCounting.Paper.CountingSchubertTransversePartialOrbit
public import SchubertCounting.Paper.CountingSchubertTransversePartialCells
public import SchubertCounting.Paper.CountingSchubertTransversePartialTranslate
public import SchubertCounting.Paper.CountingSchubertTransversePartialReadback
public import SchubertCounting.Paper.CountingSchubertTransversePartialPoints
public import SchubertCounting.Paper.CountingSchubertTransversePartialAffineRetract
public import SchubertCounting.FlagVarieties.Foundations.Schemes.AffinePointAlgebraHom
public import SchubertCounting.FlagVarieties.Foundations.Flags.SelectedChartIncidencePolynomial

/-! # Local scheme identification of a minimal partial Schubert cell -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties FlagVarieties.Foundations
open FlagVarieties.Foundations.QuotientCharts SchubertIntersections
open scoped Matrix
universe u
variable {K : Type u} [Field K] {n s : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "CellRing" => fun w => MvPolynomial (CellIndex w) K

private noncomputable def pivotCellFlag (w : Equiv.Perm (Fin n)) : CoordinateFlag (CellRing w) n :=
  cellFlag w MvPolynomial.X

private theorem inBigCell_pivotCellFlag (w : Equiv.Perm (Fin n)) :
    InBigCell w (pivotCellFlag (K := K) w) :=
  inBigCell_matrixFlag_perm_mul w (cellLower_isLowerUnitriangular w _)

/-- The `i`-th quotient step of the partial flag scheme, followed by the action of `G⁻¹` on the
selected chart scheme. -/
noncomputable def inverseTranslatedPartialStep (d : Fin s → Fin (n + 1)) (G : Mat K)
    (hG : IsUnit G.det) (i : Fin s) :
    partialFlagScheme K d ⟶ selectedChartScheme K n (n - (d i).val) :=
  partialFlagStep K d i ≫ selectedMatrixAction K _ G⁻¹
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det G hG))

private noncomputable def partialCellChartEvaluation (v : Equiv.Perm (Fin n)) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n - j.val) × Fin (n - (n - j.val))) K →ₐ[K] CellRing v :=
  (bigCellParameters K (inBigCell_pivotCellFlag v)).comp (selectedFlagChartVariables K j)

private theorem translatedPartialCellMap_step (d : Fin s → Fin (n + 1)) (G : Mat K)
    (hG : IsUnit G.det) (w : Equiv.Perm (Fin n)) (i : Fin s) :
    translatedPartialCellMap d G hG w ≫ inverseTranslatedPartialStep d G hG i =
      selectedChartPointMap K (bigCellSelection w (d i)) (partialCellChartEvaluation w (d i)) := by
  let P := CellRing w
  let M : Mat P := cellMatrix w MvPolynomial.X
  let hM := cellMatrix_isUnit_det w (MvPolynomial.X : CellIndex w → P)
  let Gi := G⁻¹
  let hGi := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det G hG)
  let B := (G.map (algebraMap K P)) * M
  have hB : IsUnit B.det := by
    change IsUnit ((G.map (algebraMap K P)) * M).det
    rw [Matrix.det_mul]
    exact (isUnit_det_map _ hG).mul hM
  let e := (Gi.map (algebraMap K P)).toLinearEquiv'
    (RingFlag.matrixBaseChange_isUnit Gi hGi).invertible
  have hstep : grassmannianTransport ((matrixFlag B hB).step (d i)) e =
      (pivotCellFlag (K := K) w).step (d i) := by
    apply Module.Grassmannian.ext
    rw [grassmannianTransport_submodule, matrixFlag_step]
    change ((stdSpan P n (d i).val).map (Matrix.toLin' B)).map
      (↑((Gi.map (algebraMap K P)).toLinearEquiv'
        (RingFlag.matrixBaseChange_isUnit Gi hGi).invertible) : Module.End P (Fin n → P)) =
      ((matrixFlag M hM).step (d i)).toSubmodule
    rw [Matrix.toLinearEquiv'_apply, ← Submodule.map_comp, Matrix.toLin'_apply' B,
      ← Matrix.mulVecLin_mul, ← Matrix.toLin'_apply', matrixFlag_step]
    have hcancel : Gi.map (algebraMap K P) * B = M := by
      change G⁻¹.map (algebraMap K P) * (G.map (algebraMap K P) * M) = M
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hG]
      rw [Matrix.map_one _ (map_zero (algebraMap K P)) (map_one (algebraMap K P)), Matrix.one_mul]
    rw [hcancel]
  simp only [translatedPartialCellMap, inverseTranslatedPartialStep, Category.assoc]
  rw [← Category.assoc (completeToPartialFlag K d), completeToPartialFlag_step]
  change FlagScheme.ofRingFlag K (matrixFlag M hM) ≫ flagMatrixTranslation G hG ≫
      selectedFlagChartSchemeStep K n (d i) ≫ selectedMatrixAction K _ Gi hGi = _
  rw [← Category.assoc (FlagScheme.ofRingFlag K (matrixFlag M hM)), flagMatrixTranslation_point]
  change simultaneousFlagRelativeMorphism K (matrixFlag B hB) ≫
    selectedFlagChartSchemeStep K n (d i) ≫
    selectedMatrixAction K _ Gi hGi = _
  rw [← Category.assoc, simultaneousFlagRelativeMorphism_step, selected_matrix_action_point, hstep]
  exact bigCell_step_to_selectedChart (inBigCell_pivotCellFlag w) (d i)

/-- The simultaneous pivot open for a projected cell, after translating its
reference flag to the standard reference frame. -/
noncomputable def translatedPartialPivotOpen (d : Fin s → Fin (n + 1)) (G : Mat K)
    (hG : IsUnit G.det) (w : Equiv.Perm (Fin n)) : (partialFlagScheme K d).Opens :=
  ⨅ i, inverseTranslatedPartialStep d G hG i ⁻¹ᵁ
    (selectedChartSchemeChart K n (n - (d i).val) (bigCellSelection w (d i))).opensRange

/-- The translated cell map lands in the translated simultaneous pivot open. -/
theorem translatedPartialCellMap_range (d : Fin s → Fin (n + 1)) (G : Mat K)
    (hG : IsUnit G.det) (w : Equiv.Perm (Fin n)) :
    Set.range (translatedPartialCellMap d G hG w) ⊆
      Set.range (translatedPartialPivotOpen d G hG w).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨p, rfl⟩
  unfold translatedPartialPivotOpen
  change _ ∈ (↑((⨅ i, inverseTranslatedPartialStep d G hG i ⁻¹ᵁ
    (selectedChartSchemeChart K n (n - (d i).val) (bigCellSelection w (d i))).opensRange) :
      (partialFlagScheme K d).Opens) : Set (partialFlagScheme K d))
  rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  intro i
  change inverseTranslatedPartialStep d G hG i (translatedPartialCellMap d G hG w p) ∈
    Set.range (selectedChartSchemeChart K n (n - (d i).val) (bigCellSelection w (d i)))
  have h := congrArg (fun m => m p) (translatedPartialCellMap_step d G hG w i)
  rw [Scheme.Hom.comp_apply] at h
  rw [h]
  exact ⟨_, rfl⟩

private theorem translatedPartialCellMap_toSpec (d : Fin s → Fin (n + 1)) (G : Mat K)
    (hG : IsUnit G.det) (w : Equiv.Perm (Fin n)) :
    translatedPartialCellMap d G hG w ≫ partialFlagToSpec K d =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
  simp only [translatedPartialCellMap, Category.assoc, completeToPartialFlag_toSpec,
    flagMatrixTranslation, FlagScheme.action_toSpec, pullback.lift_snd_assoc, Category.id_comp,
    affineSchubertCellMap, FlagScheme.ofRingFlag_toSpec]
  rfl

private noncomputable def pivotOpenQuotient (d : Fin s → Fin (n + 1)) (G : Mat K)
    (hG : IsUnit G.det) (w : Equiv.Perm (Fin n)) (i : Fin s) :
    (translatedPartialPivotOpen d G hG w).toScheme ⟶
      Spec (.of (MvPolynomial (Fin (n - (d i).val) × Fin (n - (n - (d i).val))) K)) :=
  IsOpenImmersion.lift (selectedChartSchemeChart K n (n - (d i).val) (bigCellSelection w (d i)))
    ((translatedPartialPivotOpen d G hG w).ι ≫ inverseTranslatedPartialStep d G hG i) (by
      rintro _ ⟨p, rfl⟩
      have h := iInf_le (fun j =>
        inverseTranslatedPartialStep d G hG j ⁻¹ᵁ
          (selectedChartSchemeChart K n (n - (d j).val) (bigCellSelection w (d j))).opensRange) i
      exact h p.2)

/-- The affine map of a minimal partial Schubert cell is a closed immersion on
its simultaneous pivot open. Its retraction reads the original inversion entries. -/
theorem translatedPartialCell_closed_on_pivot (d : Fin s → Fin (n + 1)) (G : Mat K)
    (hG : IsUnit G.det) (w : Equiv.Perm (Fin n)) (hw : PartialSchubertMinimal d w) :
    IsClosedImmersion (IsOpenImmersion.lift (translatedPartialPivotOpen d G hG w).ι
      (translatedPartialCellMap d G hG w) (translatedPartialCellMap_range d G hG w)) := by
  classical
  let U := translatedPartialPivotOpen d G hG w
  let c := translatedPartialCellMap d G hG w
  let f : Spec (.of (CellRing w)) ⟶ U.toScheme := IsOpenImmersion.lift U.ι c
    (translatedPartialCellMap_range d G hG w)
  let q := pivotOpenQuotient d G hG w
  let B (i : Fin s) := MvPolynomial (Fin (n - (d i).val) × Fin (n - (n - (d i).val))) K
  let ev (i : Fin s) : B i →ₐ[K] CellRing w := partialCellChartEvaluation w (d i)
  have hfc : f ≫ U.ι = c := IsOpenImmersion.lift_fac _ _ _
  have hq (i : Fin s) : f ≫ q i = Spec.map (CommRingCat.ofHom (ev i).toRingHom) := by
    apply (cancel_mono (selectedChartSchemeChart K n _ (bigCellSelection w (d i)))).mp
    rw [Category.assoc, show q i ≫ selectedChartSchemeChart K n _ (bigCellSelection w (d i)) =
      U.ι ≫ inverseTranslatedPartialStep d G hG i from IsOpenImmersion.lift_fac _ _ _,
      ← Category.assoc, hfc]
    exact translatedPartialCellMap_step d G hG w i
  choose k t hk using fun p : CellIndex w =>
    partial_cell_coordinate_from_quotient (R := K) (A := CellRing w) d hw p
  let v (p : CellIndex w) : B (k p) :=
    -selectedPresentationMap K (bigCellSelection w (d (k p))) (AlgHom.id K (B (k p)))
      (Pi.single (w p.val.1) 1) (t p)
  let x (p : CellIndex w) : Γ(U.toScheme, ⊤) :=
    (q (k p)).appTop ((Scheme.ΓSpecIso (CommRingCat.of (B (k p)))).inv (v p))
  have hx (p : CellIndex w) :
      (Scheme.ΓSpecIso (CommRingCat.of (CellRing w))).hom (f.appTop (x p)) = MvPolynomial.X p := by
    have hγ : (f ≫ q (k p)).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (CellRing w))).hom =
        (Scheme.ΓSpecIso (CommRingCat.of (B (k p)))).hom ≫
          CommRingCat.ofHom (ev (k p)).toRingHom := by
      rw [hq, Scheme.ΓSpecIso_naturality]
    have hh := congrArg (fun h => h ((Scheme.ΓSpecIso (CommRingCat.of (B (k p)))).inv (v p))) hγ
    change (Scheme.ΓSpecIso (CommRingCat.of (CellRing w))).hom (f.appTop (x p)) =
      ev (k p) ((Scheme.ΓSpecIso (CommRingCat.of (B (k p)))).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (B (k p)))).inv (v p))) at hh
    rw [Iso.inv_hom_id_apply] at hh
    rw [hh]
    have hP := bigCellParameters_step (R := K) (inBigCell_pivotCellFlag (K := K) w) (d (k p))
    change selectedChartPoint K (bigCellSelection w (d (k p))) (ev (k p)) =
      (cellFlag w (MvPolynomial.X : CellIndex w → CellRing w)).step (d (k p)) at hP
    dsimp only [v]
    rw [map_neg, selectedPresentationMap_map_basis, AlgHom.comp_id]
    exact hk p _ _ hP
  have hb : f ≫ U.ι ≫ partialFlagToSpec K d = Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
    rw [← Category.assoc, hfc, translatedPartialCellMap_toSpec]
  obtain ⟨r, hr, hfr⟩ := affine_space_retract_from_sections f
    (U.ι ≫ partialFlagToSpec K d) hb x hx
  let _ : IsSeparated (U.ι ≫ partialFlagToSpec K d) := inferInstance
  let _ : IsSeparated (r ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C)) := hr.symm ▸ inferInstance
  let _ : IsSeparated r := IsSeparated.of_comp r (Spec.map (CommRingCat.ofHom MvPolynomial.C))
  let _ : IsClosedImmersion (f ≫ r) := hfr.symm ▸ inferInstance
  exact IsClosedImmersion.of_comp f r

/-- Evaluation of the translated projected cell map over any coefficient algebra. -/
theorem translatedPartialCellMap_point {A : Type u} [CommRing A] [Algebra K A]
    (d : Fin s → Fin (n + 1)) (G : Mat K) (hG : IsUnit G.det) (w : Equiv.Perm (Fin n))
    (x : CellIndex w → A) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
      translatedPartialCellMap d G hG w =
      FlagScheme.ofRingFlag K (matrixFlag (G.map (algebraMap K A) * cellMatrix w x)
        (by rw [Matrix.det_mul]; exact (isUnit_det_map _ hG).mul (cellMatrix_isUnit_det w x))) ≫
        completeToPartialFlag K d := by
  rw [translatedPartialCellMap, ← Category.assoc, affineSchubertCellMap_point, ← Category.assoc]
  change (FlagScheme.ofRingFlag K (matrixFlag (cellMatrix w x) (cellMatrix_isUnit_det w x)) ≫
    flagMatrixTranslation G hG) ≫ completeToPartialFlag K d = _
  rw [flagMatrixTranslation_point]

/-- The rational points of the translated partial cell lie in its pivot open. -/
theorem translatedPartialCell_point_mem_pivot (d : Fin s → Fin (n + 1)) (G H : Mat K)
    (hG : IsUnit G.det) (hH : IsUnit H.det) (w : Equiv.Perm (Fin n))
    (h : InTranslatedPartialSchubertCell d G H hG hH w) :
    (FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ completeToPartialFlag K d)
      (IsLocalRing.closedPoint K) ∈ translatedPartialPivotOpen d G hG w := by
  obtain ⟨x, hx⟩ := h
  let hs : IsUnit (G * cellMatrix w x).det := by
    rw [Matrix.det_mul]
    exact hG.mul (cellMatrix_isUnit_det w x)
  have h' := (partial_ofRingFlag_eq_iff (R := K) d
    (matrixFlag H hH) (matrixFlag (G * cellMatrix w x) hs)).mpr
    (fun i => Module.Grassmannian.ext (hx i))
  have he : Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) ≫
      translatedPartialCellMap d G hG w =
        FlagScheme.ofRingFlag K (matrixFlag (G * cellMatrix w x) hs) ≫
      completeToPartialFlag K d := by
    have hm : G.map (algebraMap K K) * cellMatrix w x = G * cellMatrix w x := by
      rw [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]
    exact (translatedPartialCellMap_point d G hG w x).trans
      (congrArg (fun P => FlagScheme.ofRingFlag K P ≫ completeToPartialFlag K d)
        (matrixFlag_congr' hm))
  rw [h', ← he]
  have hr := translatedPartialCellMap_range d G hG w
  rw [Scheme.Opens.range_ι] at hr
  exact hr ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩

/-- On the simultaneous pivot chart the scheme-theoretic Schubert closure
has exactly the points of its affine cell, including over a local ring
with nilpotents. -/
theorem translatedPartialCell_factor_of_local {A : Type u} [CommRing A] [Algebra K A]
    [IsLocalRing A]
    (d : Fin s → Fin (n + 1)) (G : Mat K) (hG : IsUnit G.det) (w : Equiv.Perm (Fin n))
    (hw : PartialSchubertMinimal d w) (p : Spec (.of A) ⟶ partialFlagScheme K d)
    (hp : p ≫ partialFlagToSpec K d = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (hmem : p (IsLocalRing.closedPoint A) ∈ translatedPartialPivotOpen d G hG w)
    (hfac : translatedPartialSchubertClosureIdeal d G hG w ≤ p.ker) :
    ∃ x : CellIndex w → A, p = FlagScheme.ofRingFlag K
      (matrixFlag (G.map (algebraMap K A) * cellMatrix w x)
        (by rw [Matrix.det_mul]; exact (isUnit_det_map _ hG).mul (cellMatrix_isUnit_det w x))) ≫
        completeToPartialFlag K d := by
  let U := translatedPartialPivotOpen d G hG w
  let c := translatedPartialCellMap d G hG w
  let f : Spec (.of (CellRing w)) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι c (translatedPartialCellMap_range d G hG w)
  have hfc : f ≫ U.ι = c := IsOpenImmersion.lift_fac _ _ _
  have hU : p ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem p hmem
  have hrange : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ p ⁻¹ᵁ U
    rw [hU]
    trivial
  let pU := IsOpenImmersion.lift U.ι p hrange
  have hpU : pU ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  have hker : (f ≫ U.ι).ker ≤ p.ker := by
    rw [hfc, translatedPartialCellMap_ker]
    exact hfac
  let z : Spec (.of A) ⟶ (f ≫ U.ι).image := p.toImage ≫ Scheme.IdealSheafData.inclusion hker
  have hz : z ≫ (f ≫ U.ι).imageι = p := by
    change (p.toImage ≫ Scheme.IdealSheafData.inclusion hker) ≫ (f ≫ U.ι).ker.subschemeι = p
    rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]
  let _ : IsClosedImmersion f := translatedPartialCell_closed_on_pivot d G hG w hw
  let _ : QuasiSeparatedSpace (partialFlagScheme K d) :=
    quasiSeparatedSpace_of_quasiSeparated (partialFlagToSpec K d)
  obtain ⟨q, hq⟩ := factor_open_chart_image f U.ι pU z (hpU.trans hz.symm)
  have h : q ≫ c = p := by
    rw [← hfc, ← Category.assoc, hq, hpU]
  have hqb : q ≫ Spec.map (CommRingCat.ofHom (algebraMap K (CellRing w))) =
      Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
    change q ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = _
    rw [← translatedPartialCellMap_toSpec d G hG w, ← Category.assoc, h, hp]
  let e := affinePointAlgebraHom K q hqb
  let x : CellIndex w → A := e ∘ MvPolynomial.X
  have he : MvPolynomial.aeval x = e := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X x i
  have hq' : Spec.map (CommRingCat.ofHom (MvPolynomial.aeval x).toRingHom) = q := by
    rw [he]
    exact affinePointAlgebraHom_spec K q hqb
  refine ⟨x, ?_⟩
  rw [← h, ← hq']
  exact translatedPartialCellMap_point d G hG w x

end Counting
