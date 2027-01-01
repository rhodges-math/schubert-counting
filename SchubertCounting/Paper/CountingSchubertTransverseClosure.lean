module

public import SchubertCounting.Paper.CountingSchubertTransverseAvoidBoundary
public import SchubertCounting.Paper.CountingSchubertTransverseBigCell
public import SchubertCounting.Paper.CountingSchubertTransverseCellMotion
public import SchubertCounting.Paper.CountingSchubertTransverseClosedScheme
public import SchubertCounting.Paper.CountingSchubertTransverseDualFlag
public import SchubertCounting.Paper.CountingSchubertTransverseRingCell
public import SchubertCounting.Paper.CountingSchubertTransverseSchemeDual

/-! # Finite reduced balanced intersections of complete Schubert closures -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties FlagVarieties.Foundations
open Schubert Schubert.Geometry SchubertIntersections
open FlagVarieties.Foundations.QuotientCharts

universe u
variable {K : Type u} [Field K] {n : ℕ}
local notation "D" => DualNumber K
local notation "Mat" => Matrix (Fin n) (Fin n)
/-- The ground field is an algebra over the dual numbers through the first projection. -/
local instance closureReductionAlgebra : Algebra D K :=
    (TrivSqZeroExt.fstHom K K K).toRingHom.toAlgebra
local notation "unitOfDet" => fun M => Iff.mpr (Matrix.isUnit_iff_isUnit_det M)
local notation "reducePoint" =>
  Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (TrivSqZeroExt.fstHom K K K)))
local notation "dualBase" => Spec.map (CommRingCat.ofHom (algebraMap K D))

private theorem relativePosition_inBigCell (G H : Mat K) (hG : IsUnit G.det) (hH : IsUnit H.det)
    (w : Equiv.Perm (Fin n))
    (hr : SchubertRelativePosition w (conormalFrameFlag H (unitOfDet H hH))
      (conormalFrameFlag G (unitOfDet G hG))) :
    InBigCell w (matrixFlag (G⁻¹ * H) (by
      rw [Matrix.det_mul]; exact (Matrix.isUnit_nonsing_inv_det G hG).mul hH)) := by
  obtain ⟨T, hT, hE, hF⟩ := hr
  have hdT := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hdP := (Matrix.isUnit_iff_isUnit_det (permBlock w : Mat K)).mp (conormal_permBlock_isUnit w)
  have eE : matrixFlag G hG = matrixFlag T hdT := by
    have h := congrArg RingFlag.ofFieldFlag hE.symm
    simpa only [conormalFrameFlag, RingFlag.ofFieldFlag_toFieldFlag] using h
  let U := G⁻¹ * T
  have hu : U.IsUpperTriangular := (matrixFlag_eq_iff G T hG hdT).mp eE
  have hU : IsUnit U.det := by
    rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det G hG).mul hdT
  have hGi := Matrix.isUnit_nonsing_inv_det G hG
  let e := (G⁻¹ : Mat K).toLinearEquiv' (unitOfDet _ hGi).invertible
  have hF₀ : matrixFlag (T * permBlock w) (by rw [Matrix.det_mul]; exact hdT.mul hdP) =
      matrixFlag H hH := by
    have h := congrArg RingFlag.ofFieldFlag hF
    simpa only [conormalFrameFlag, RingFlag.ofFieldFlag_toFieldFlag] using h
  have h₁ := matrixFlag_transport (T * permBlock w) G⁻¹
    (by rw [Matrix.det_mul]; exact hdT.mul hdP)
    (by rw [Matrix.det_mul, Matrix.det_mul]; exact hGi.mul (hdT.mul hdP)) e rfl
  have h₂ := matrixFlag_transport H G⁻¹ hH
    (by rw [Matrix.det_mul]; exact hGi.mul hH) e rfl
  have hr' : matrixFlag (U * permBlock w) (by rw [Matrix.det_mul]; exact hU.mul hdP) =
      matrixFlag (G⁻¹ * H) (by rw [Matrix.det_mul]; exact hGi.mul hH) :=
    (matrixFlag_congr' (Matrix.mul_assoc G⁻¹ T (permBlock w))).trans
      (h₁.symm.trans ((congrArg (fun P => P.transport e) hF₀).trans h₂))
  exact hr' ▸ inBigCell_matrixFlag_upper_perm w hu hU

private theorem translate_back_dualFlag (G : Mat K) (hG : IsUnit G.det)
    (M : Mat D) (hM : IsUnit M.det) (w : Equiv.Perm (Fin n)) (x : CellIndex w → D)
    (h : matrixFlag ((G⁻¹ : Mat K).map (algebraMap K D) * M) (by
      rw [Matrix.det_mul]; exact (isUnit_det_map (algebraMap K D)
        (Matrix.isUnit_nonsing_inv_det G hG)).mul hM) = cellFlag w x) :
    matrixFlag M hM = matrixFlag (dualFrame G 0 * cellMatrix w x) (by
      rw [Matrix.det_mul]; exact (dualFrame_isUnit_det G 0 hG).mul
        (cellMatrix_isUnit_det w x)) := by
  let G' := dualFrame G 0
  let Gᵢ' := (G⁻¹ : Mat K).map (algebraMap K D)
  have hG' := dualFrame_isUnit_det G 0 hG
  have hGᵢ' := isUnit_det_map (algebraMap K D) (Matrix.isUnit_nonsing_inv_det G hG)
  have he : G' * Gᵢ' = 1 := by
    change dualFrame G 0 * (G⁻¹ : Mat K).map (algebraMap K D) = 1
    rw [dualFrame_const, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hG]
    exact Matrix.map_one _ (map_zero (algebraMap K D)) (map_one (algebraMap K D))
  let e := G'.toLinearEquiv' (unitOfDet G' hG').invertible
  have h₁ := matrixFlag_transport (Gᵢ' * M) G' (by rw [Matrix.det_mul]; exact hGᵢ'.mul hM)
    (by rw [Matrix.det_mul, Matrix.det_mul]; exact hG'.mul (hGᵢ'.mul hM)) e rfl
  have h₂ := matrixFlag_transport (cellMatrix w x) G' (cellMatrix_isUnit_det _ _)
    (by rw [Matrix.det_mul]; exact hG'.mul (cellMatrix_isUnit_det w x)) e rfl
  have hmul : M = G' * (Gᵢ' * M) := by rw [← Matrix.mul_assoc, he, Matrix.one_mul]
  exact (matrixFlag_congr' hmul).trans
    (h₁.symm.trans ((congrArg (fun P => P.transport e) h).trans h₂))

variable [IsAlgClosed K] {ι : Type*} [Fintype ι]

/-- In an expected-dimension-zero transverse intersection of complete Schubert
closures, the intersection scheme is finite and reduced. -/
theorem translatedSchubert_finite_reduced (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det)
    (w : ι → Equiv.Perm (Fin n))
    (htrans : ∀ F : CompleteFlag K n, Function.Surjective
      (schubertNormalMap F (fun a => conormalFrameFlag (G a) (unitOfDet _ (hG a)))))
    (hdim : (∑ a : ι, (FinPermutation.length (Fin.revPerm : FinPermutation n) -
      FinPermutation.length (w a))) = FinPermutation.length (Fin.revPerm : FinPermutation n)) :
    IsFinite ((translatedSchubertIdeal G hG w).subschemeι ≫ FlagScheme.toSpec K n) ∧
      IsReduced (translatedSchubertIdeal G hG w).subscheme := by
  let I := translatedSchubertIdeal G hG w
  let f := I.subschemeι ≫ FlagScheme.toSpec K n
  let _ : IsProper f := translatedSchubert_isProper G hG w
  apply proper_finite_reduced_of_unique_dual I.subscheme f
  intro p hp
  have hlift (z : Spec (.of D) ⟶ I.subscheme)
      (hr : reducePoint ≫ z = p) (hz : z ≫ f = dualBase) :
      z ≫ I.subschemeι = dualBase ≫ p ≫ I.subschemeι := by
    obtain ⟨P, hP⟩ := FlagScheme.exists_eq_ofRingFlag (z ≫ I.subschemeι)
      (by rw [Category.assoc]; exact hz)
    obtain ⟨H, A, hH, hP'⟩ := exists_dual_frame P
    let M := dualFrame H (A * H)
    let hM := dualFrame_isUnit_det H (A * H) hH
    have hZ : FlagScheme.ofRingFlag K (matrixFlag M hM) = z ≫ I.subschemeι :=
      (congrArg (FlagScheme.ofRingFlag K) hP').trans hP
    have hP₀ : FlagScheme.ofRingFlag K (matrixFlag H hH) = p ≫ I.subschemeι := by
      have he := dualFlagReduction_point (matrixFlag M hM)
      change reducePoint ≫ FlagScheme.ofRingFlag K (matrixFlag M hM) =
        FlagScheme.ofRingFlag K (coordinateRingFlagBaseChange (B := K) (matrixFlag M hM)) at he
      rw [dual_frame_flag_specialize, hZ, ← Category.assoc, hr] at he
      exact he.symm
    let hGᵢ (a : ι) := Matrix.isUnit_nonsing_inv_det (G a) (hG a)
    let R (a : ι) := flagMatrixTranslation (G a)⁻¹ (hGᵢ a)
    let H' (a : ι) := (G a)⁻¹ * H
    have hH' (a : ι) : IsUnit (H' a).det := by
      rw [show H' a = (G a)⁻¹ * H from rfl, Matrix.det_mul]
      exact (hGᵢ a).mul hH
    have hPr (a : ι) : p ≫ I.subschemeι ≫ R a =
        FlagScheme.ofRingFlag K (matrixFlag (H' a) (hH' a)) := by
      rw [← Category.assoc, ← hP₀]
      exact (flagMatrixTranslation_point (G a)⁻¹ (hGᵢ a) H hH).trans
        (congrArg (FlagScheme.ofRingFlag K) (matrixFlag_congr' (by ext i j; rfl)))
    have hmem (a : ι) : FlagScheme.ofRingFlag K (matrixFlag (H' a) (hH' a))
        (IsLocalRing.closedPoint K) ∈ (schubertVariety K n (w a)).support := by
      obtain ⟨p', hp'⟩ := translatedSchubert_point_factors G hG w a p
      rw [← hPr a, ← hp']
      change (schubertVariety K n (w a)).subschemeι (p' (IsLocalRing.closedPoint K)) ∈
        ((schubertVariety K n (w a)).support : Set (FlagScheme K n))
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨_, rfl⟩
    let F := conormalFrameFlag H (unitOfDet H hH)
    let E (a : ι) := conormalFrameFlag (G a) (unitOfDet _ (hG a))
    have hrel := transverse_closures_avoid_boundary G
      (fun a => unitOfDet _ (hG a)) H (unitOfDet _ hH) w hmem (htrans F) hdim
    have hnormal (a : ι) : Matrix.toLin' A ∈ flagStabilizer F ⊔ flagStabilizer (E a) := by
      let N := ((G a)⁻¹ : Mat K).map (algebraMap K D) * M
      have hn : IsUnit N.det := by
        change IsUnit (((G a)⁻¹ : Mat K).map (algebraMap K D) * M).det
        rw [Matrix.det_mul]
        exact (isUnit_det_map (algebraMap K D) (hGᵢ a)).mul hM
      have hZr : z ≫ I.subschemeι ≫ R a =
          FlagScheme.ofRingFlag K (matrixFlag N hn) := by
        rw [← Category.assoc, ← hZ]
        exact flagMatrixTranslation_point (G a)⁻¹ (hGᵢ a) M hM
      have hNred : dualFlagReduction (matrixFlag N hn) = matrixFlag (H' a) (hH' a) := by
        apply FlagScheme.ofRingFlag_injective (R := K)
        rw [← dualFlagReduction_point, ← hZr, ← Category.assoc, hr, hPr]
      have hNc : InBigCell (w a) (matrixFlag N hn) :=
        dual_flag_inBigCell_of_reduction _ _ (hNred.symm ▸
          relativePosition_inBigCell (G a) H (hG a) hH (w a) (hrel a))
      obtain ⟨p', hp'⟩ := translatedSchubert_point_factors G hG w a z
      obtain ⟨x, hx, -⟩ := schubert_factor_in_pivot_chart (w a) _ hNc p' (hp'.trans hZr)
      have he := translate_back_dualFlag (G a) (hG a) M hM (w a) x hx.symm
      exact schubert_dual_normal_of_cell (G a) H A (hG a) hH (w a) x _ he
    have hcodim (a : ι) : Module.finrank K (SchubertNormal F (E a)) =
        FinPermutation.length (Fin.revPerm : FinPermutation n) - FinPermutation.length (w a) := by
      have h : Module.finrank K (SchubertNormal F (E a)) + FinPermutation.length (w a) =
          FinPermutation.length (Fin.revPerm : FinPermutation n) :=
        schubert_normal_finrank_relativePosition (hrel a)
      omega
    have hd : (∑ a, Module.finrank K (SchubertNormal F (E a))) =
        Module.finrank K (FlagTangentQuotient F) := by
      simp only [hcodim, flag_tangent_quotient_finrank]
      exact hdim
    have hstab := schubert_tangent_zero_of_normal F E (htrans F) hd (Matrix.toLin' A) hnormal
    have hconst : matrixFlag (dualFrame H 0) (dualFrame_isUnit_det H 0 hH) = matrixFlag M hM := by
      have h := (dual_frame_flag_eq_iff H 0 A hH).mpr
        (by simpa only [sub_zero] using
          (conormal_frame_stabilizer_iff H A (unitOfDet _ hH)).mp hstab)
      simpa only [Matrix.zero_mul] using h
    have hbase : dualBase ≫ FlagScheme.ofRingFlag K (matrixFlag H hH) =
        FlagScheme.ofRingFlag K (matrixFlag (dualFrame H 0) (dualFrame_isUnit_det H 0 hH)) := by
      rw [FlagScheme.ofRingFlag_baseChange]
      exact congrArg (FlagScheme.ofRingFlag K)
        ((matrixFlag_map H hH (dualFrame_const H ▸ dualFrame_isUnit_det H 0 hH)).trans
          (matrixFlag_congr' (dualFrame_const H).symm))
    rw [← hZ, ← hP₀, hbase, hconst]
  constructor
  intro a b
  apply Subtype.ext
  apply (cancel_mono I.subschemeι).mp
  exact (hlift a.val a.prop.1 a.prop.2).trans (hlift b.val b.prop.1 b.prop.2).symm

/-- A nonempty principal open in the product of reversal flag charts gives transverse
Schubert cell normal maps for every tuple of permutations. On the same open, each
expected-dimension-zero intersection of translated Schubert closures is finite and reduced. -/
theorem exists_complete_flag_transverse_open :
    ∃ p : MvPolynomial (ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n))) K, p ≠ 0 ∧
      ∀ x : ι → CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) → K,
        MvPolynomial.aeval (fun a : ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) =>
          x a.1 a.2) p ≠ 0 →
        let G (a : ι) := cellMatrix Fin.revPerm (x a)
        let hG (a : ι) := cellMatrix_isUnit_det Fin.revPerm (x a)
        (∀ F : CompleteFlag K n, Function.Surjective
          (schubertNormalMap F (fun a => conormalFrameFlag (G a) (unitOfDet _ (hG a))))) ∧
        ∀ w : ι → Equiv.Perm (Fin n),
          (∑ a : ι, (FinPermutation.length (Fin.revPerm : FinPermutation n) -
            FinPermutation.length (w a))) = FinPermutation.length (Fin.revPerm : FinPermutation n) →
          IsFinite ((translatedSchubertIdeal G hG w).subschemeι ≫ FlagScheme.toSpec K n) ∧
            IsReduced (translatedSchubertIdeal G hG w).subscheme := by
  obtain ⟨p, hp, hopen⟩ := exists_bigCell_normal_open (K := K) (n := n) (ι := ι)
  refine ⟨p, hp, fun x hx => ⟨hopen x hx, fun w hw => ?_⟩⟩
  exact translatedSchubert_finite_reduced _ _ w (hopen x hx) hw


/-- A single nonempty principal open of complete reference flags gives transverse
normal maps for all retained chains of subspaces. -/
theorem exists_partial_flag_normal_open :
    ∃ p : MvPolynomial (ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n))) K, p ≠ 0 ∧
      ∀ x : ι → CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) → K,
        MvPolynomial.aeval (fun a : ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) =>
          x a.1 a.2) p ≠ 0 →
        ∀ P : Set (Submodule K (CoordinateSpace K n)), IsChain (· ≤ ·) P →
          Function.Surjective (partialSchubertNormalMap P (fun a =>
            conormalFrameFlag (cellMatrix Fin.revPerm (x a))
              (unitOfDet _ (cellMatrix_isUnit_det Fin.revPerm (x a))))) := by
  obtain ⟨p, hp, hopen⟩ := exists_bigCell_normal_open (K := K) (n := n) (ι := ι)
  exact ⟨p, hp, fun x hx P hP => partial_schubert_normal_surj P hP _ (hopen x hx)⟩


end Counting
