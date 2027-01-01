module

public import SchubertCounting.Paper.CountingSchubertTransversePartialAvoidBoundary
public import SchubertCounting.Paper.CountingSchubertTransversePartialPivotChart

/-! # Finite reduced balanced intersections of partial Schubert closures -/

@[expose] public section

namespace Counting

open AlgebraicGeometry CategoryTheory FlagVarieties FlagVarieties.Foundations
open FlagVarieties.Foundations.QuotientCharts Schubert Schubert.Geometry SchubertIntersections
open scoped Matrix
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] {n s : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "D" => DualNumber K
local notation "End" => Module.End K (CoordinateSpace K n)
local notation "unitOfDet" => fun M => Iff.mpr (Matrix.isUnit_iff_isUnit_det M)
local notation "reducePoint" => Spec.map
    (CommRingCat.ofHom (AlgHom.toRingHom (TrivSqZeroExt.fstHom K K K)))
local notation "dualBase" => Spec.map (CommRingCat.ofHom (algebraMap K D))

omit [IsAlgClosed K] in
private theorem partial_dual_ofRingFlag_eq_iff (d : Fin s → Fin (n + 1))
    (F G : CoordinateFlag D n) :
    FlagScheme.ofRingFlag K F ≫ completeToPartialFlag K d =
      FlagScheme.ofRingFlag K G ≫ completeToPartialFlag K d ↔ ∀ i, F.step (d i) = G.step (d i) := by
  obtain ⟨v, hv⟩ := FlagVarieties.exists_inBigCell (dualFlagReduction F)
  obtain ⟨w, hw⟩ := FlagVarieties.exists_inBigCell (dualFlagReduction G)
  exact partial_ofRingFlag_eq_iff_of_pivot d F G (dual_flag_inBigCell_of_reduction _ _ hv)
    (dual_flag_inBigCell_of_reduction _ _ hw)

private theorem exists_partial_rational_frame (d : Fin s → Fin (n + 1))
    (p : Spec (.of K) ⟶ partialFlagScheme K d) (hp : p ≫ partialFlagToSpec K d = 𝟙 _) :
    ∃ (H : Mat K) (hH : IsUnit H.det),
      FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ completeToPartialFlag K d = p := by
  let g := completeToPartialFlag K d
  have hmem : p (IsLocalRing.closedPoint K) ∈ Set.range g := g.surjective _
  obtain ⟨q, hq, hq'⟩ := exists_point_lift_of_mem_range (FlagScheme.toSpec K n)
    (partialFlagToSpec K d) g (completeToPartialFlag_toSpec K d) p hp hmem
  obtain ⟨F, hF⟩ := FlagScheme.exists_eq_ofRingFlag q
    (by rw [hq, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id])
  obtain ⟨H, hH, hH'⟩ := exists_matrixFlag_eq F
  exact ⟨H, hH, (congrArg (fun m => m ≫ g)
    ((congrArg (FlagScheme.ofRingFlag K) hH').trans hF)).trans hq'⟩

omit [IsAlgClosed K] in
private theorem retained_partial_chain (d : Fin s → Fin (n + 1)) (F : CompleteFlag K n) :
    IsChain (· ≤ ·) (retainedFlagSubspaces F d) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  rcases le_total (d i) (d j) with hij | hji
  · exact Or.inl (F.step_mono hij)
  · exact Or.inr (F.step_mono hji)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
/-- Every rational point of the balanced transverse overlap lies in each
prescribed projected cell. -/
theorem translatedPartialSchubert_point_in_cells
    (d : Fin s → Fin (n + 1)) (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det)
    (w : ι → FinPermutation n) (hw : ∀ a, PartialSchubertMinimal d (w a))
    (htrans : ∀ F : CompleteFlag K n, Function.Surjective (partialSchubertNormalMap
      (retainedFlagSubspaces F d) (fun a => conormalFrameFlag (G a) (unitOfDet _ (hG a)))))
    (hdim : (∑ a, (partialFlagDimension d - (w a).length)) = partialFlagDimension d)
    (p : Spec (.of K) ⟶ (translatedPartialSchubertIdeal d G hG w).subscheme)
    (hp : p ≫ (translatedPartialSchubertIdeal d G hG w).subschemeι ≫ partialFlagToSpec K d = 𝟙 _) :
    ∃ (H : Mat K) (hH : IsUnit H.det),
      FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ completeToPartialFlag K d =
        p ≫ (translatedPartialSchubertIdeal d G hG w).subschemeι ∧
          ∀ a, InTranslatedPartialSchubertCell d (G a) H (hG a) hH (w a) := by
  let I := translatedPartialSchubertIdeal d G hG w
  let p₀ := p ≫ I.subschemeι
  have hp₀ : p₀ ≫ partialFlagToSpec K d = 𝟙 _ := (Category.assoc _ _ _).trans hp
  obtain ⟨H, hH, hH'⟩ := exists_partial_rational_frame d p₀ hp₀
  let W (a : ι) := translatedPartialSchubertClosureIdeal d (G a) (hG a) (w a)
  have hWI (a) : W a ≤ I := le_iSup (fun a => W a) a
  have hmem (a) : p₀ (IsLocalRing.closedPoint K) ∈ ((W a).support : Set _) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    refine ⟨(p ≫ Scheme.IdealSheafData.inclusion (hWI a)) (IsLocalRing.closedPoint K), ?_⟩
    have hL : Scheme.IdealSheafData.inclusion (hWI a) ≫ (W a).subschemeι = I.subschemeι :=
      Scheme.IdealSheafData.inclusion_subschemeι _
    exact congrArg (fun g : Spec (.of K) ⟶ partialFlagScheme K d => g (IsLocalRing.closedPoint K))
      ((Category.assoc p _ _).trans (congrArg (fun g => p ≫ g) hL))
  exact ⟨H, hH, hH', partial_transverse_closure_mem_cells d G hG H hH w hw hdim (htrans _)
    (fun a => hH'.symm ▸ hmem a)⟩

/-- At expected dimension zero the partial Schubert overlap is finite and
reduced on the common reference open. -/
theorem translatedPartialSchubert_finite_reduced
    (d : Fin s → Fin (n + 1)) (G : ι → Mat K) (hG : ∀ a, IsUnit (G a).det)
    (w : ι → FinPermutation n) (hw : ∀ a, PartialSchubertMinimal d (w a))
    (htrans : ∀ F : CompleteFlag K n, Function.Surjective (partialSchubertNormalMap
      (retainedFlagSubspaces F d) (fun a => conormalFrameFlag (G a) (unitOfDet _ (hG a)))))
    (hdim : (∑ a, (partialFlagDimension d - (w a).length)) = partialFlagDimension d) :
    IsFinite ((translatedPartialSchubertIdeal d G hG w).subschemeι ≫ partialFlagToSpec K d) ∧
      IsReduced (translatedPartialSchubertIdeal d G hG w).subscheme := by
  classical
  let I := translatedPartialSchubertIdeal d G hG w
  let f := I.subschemeι ≫ partialFlagToSpec K d
  let _ : IsProper f := translatedPartialSchubert_isProper d G hG w
  apply proper_finite_reduced_of_unique_dual I.subscheme f
  intro p hp
  have hlift (z : Spec (.of D) ⟶ I.subscheme) (hr : reducePoint ≫ z = p) (hz : z ≫ f = dualBase) :
      z ≫ I.subschemeι = dualBase ≫ p ≫ I.subschemeι := by
    let p₀ := p ≫ I.subschemeι
    let z₀ := z ≫ I.subschemeι
    have hz₀ : z₀ ≫ partialFlagToSpec K d = dualBase := (Category.assoc _ _ _).trans hz
    obtain ⟨J, hJ, hpJ, hcJ⟩ :=
      translatedPartialSchubert_point_in_cells d G hG w hw htrans hdim p hp
    let W (a : ι) := translatedPartialSchubertClosureIdeal d (G a) (hG a) (w a)
    have hWI (a) : W a ≤ I := le_iSup (fun a => W a) a
    have hL (a) : Scheme.IdealSheafData.inclusion (hWI a) ≫ (W a).subschemeι = I.subschemeι :=
      Scheme.IdealSheafData.inclusion_subschemeι _
    have hred : reducePoint ≫ z₀ = p₀ := (Category.assoc _ _ _).symm.trans
      (congrArg (fun g => g ≫ I.subschemeι) hr)
    have hclosed : z₀ (IsLocalRing.closedPoint D) = p₀ (IsLocalRing.closedPoint K) := by
      have e :=
        congrArg (fun g : Spec (.of K) ⟶ partialFlagScheme K d => g
          (IsLocalRing.closedPoint K)) hred
      change z₀ (reducePoint (IsLocalRing.closedPoint K)) = _ at e
      let _ : IsLocalHom (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom).hom :=
        dualNumber_fst_isLocalHom
      rwa [Spec_closedPoint] at e
    have hfac (a) : W a ≤ z₀.ker := by
      rw [← (W a).ker_subschemeι, ← show (z ≫ Scheme.IdealSheafData.inclusion (hWI a)) ≫
        (W a).subschemeι = z₀ from
        (Category.assoc _ _ _).trans (congrArg (fun g => z ≫ g) (hL a))]
      exact Scheme.Hom.le_ker_comp _ _
    have hpivot (a) :
      z₀ (IsLocalRing.closedPoint D) ∈ translatedPartialPivotOpen d (G a) (hG a) (w a) := by
      rw [hclosed]
      have he := congrArg (fun g : Spec (.of K) ⟶ partialFlagScheme K d =>
        g (IsLocalRing.closedPoint K)) hpJ
      exact he ▸ translatedPartialCell_point_mem_pivot d _ _ _ _ _ (hcJ a)
    choose x hx using fun a => translatedPartialCell_factor_of_local d (G a) (hG a) (w a)
      (hw a) z₀ hz₀ (hpivot a) (hfac a)
    let N (a) := dualFrame (G a) 0 * cellMatrix (w a) (x a)
    have hN (a) : IsUnit (N a).det := by
      change IsUnit (dualFrame (G a) 0 * cellMatrix (w a) (x a)).det
      rw [Matrix.det_mul]
      exact (dualFrame_isUnit_det _ _ (hG a)).mul (cellMatrix_isUnit_det _ _)
    have hZ (a) :
      z₀ = FlagScheme.ofRingFlag K (matrixFlag (N a) (hN a)) ≫ completeToPartialFlag K d := by
      have hm : (G a).map (algebraMap K D) * cellMatrix (w a) (x a) = N a := by
        change _ = dualFrame (G a) 0 * cellMatrix (w a) (x a)
        rw [dualFrame_const]
      exact (hx a).trans (congrArg (fun Q => FlagScheme.ofRingFlag K Q ≫ completeToPartialFlag K d)
        (matrixFlag_congr' hm))
    let a₀ : ι := Classical.choice inferInstance
    obtain ⟨H, A, hH, hA⟩ := exists_dual_frame (matrixFlag (N a₀) (hN a₀))
    let M := dualFrame H (A * H)
    let hM := dualFrame_isUnit_det H (A * H) hH
    have hP : FlagScheme.ofRingFlag K (matrixFlag M hM) ≫ completeToPartialFlag K d = z₀ :=
      (congrArg (fun Q => FlagScheme.ofRingFlag K Q ≫ completeToPartialFlag K d) hA).trans
        (hZ a₀).symm
    have hpH : FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ completeToPartialFlag K d = p₀ := by
      have hm := congrArg (fun g => reducePoint ≫ g) hP
      rw [hred, ← Category.assoc, dualFlagReduction_point] at hm
      have hs : dualFlagReduction (matrixFlag M hM) = matrixFlag H hH :=
        dual_frame_flag_specialize H (A * H) hH
      rwa [hs] at hm
    have hJH (i) : (matrixFlag H hH).step (d i) = (matrixFlag J hJ).step (d i) :=
      (partial_ofRingFlag_eq_iff (R := K) d _ _).mp (hpH.trans hpJ.symm) i
    have hcH (a) : InTranslatedPartialSchubertCell d (G a) H (hG a) hH (w a) := by
      obtain ⟨y, hy⟩ := hcJ a
      exact ⟨y, fun i => (congrArg Module.Grassmannian.toSubmodule (hJH i)).trans (hy i)⟩
    let F := conormalFrameFlag H (unitOfDet _ hH)
    let E (a : ι) := conormalFrameFlag (G a) (unitOfDet _ (hG a))
    let C := retainedFlagSubspaces F d
    have hnormal (a) : Matrix.toLin' A ∈ chainStabilizer C ⊔ flagStabilizer (E a) := by
      have ht := (partial_dual_ofRingFlag_eq_iff d _ _).mp (hP.trans (hZ a))
      apply (schubert_dual_partial_cell_lift_iff d (G a) H A (hG a) hH (w a) (hcH a)).mp
      exact ⟨x a, fun i => congrArg Module.Grassmannian.toSubmodule (ht i)⟩
    have hcodim (a) : Module.finrank K (End ⧸ (chainStabilizer C ⊔ flagStabilizer (E a))) =
        partialFlagDimension d - (w a).length := by
      obtain ⟨y, hy⟩ := hcH a
      let T := G a * cellMatrix (w a) y
      have hT : IsUnit T.det := by
        change IsUnit (G a * cellMatrix (w a) y).det
        rw [Matrix.det_mul]
        exact (hG a).mul (cellMatrix_isUnit_det _ _)
      let F' := conormalFrameFlag T (unitOfDet _ hT)
      have hrel : SchubertRelativePosition (w a) F' (E a) :=
        (schubert_relativePosition_iff_cell (G a) T (hG a) hT (w a)).mpr ⟨y, rfl⟩
      have hc : retainedFlagSubspaces F' d = C := congrArg Set.range (funext fun i => (hy i).symm)
      have e := partial_normal_finrank_add_length d (hw a) hrel
      rw [hc] at e
      omega
    have hd : (∑ a, Module.finrank K (End ⧸ (chainStabilizer C ⊔ flagStabilizer (E a)))) =
        Module.finrank K (PartialFlagTangentQuotient C) := by
      rw [show Module.finrank K (PartialFlagTangentQuotient C) = partialFlagDimension d from
        partial_flag_tangent_finrank d F]
      simpa only [hcodim] using hdim
    have hstab :=
      partial_schubert_tangent_zero_of_normal C E (htrans F) hd (Matrix.toLin' A) hnormal
    have hconst := (dual_frame_retained_steps_eq_iff H 0 A hH d).mpr
      (by simpa only [sub_zero] using hstab)
    let hH' := dualFrame_isUnit_det H 0 hH
    have hsame :
      FlagScheme.ofRingFlag K (matrixFlag (dualFrame H 0) hH') ≫ completeToPartialFlag K d =
        z₀ := ((partial_dual_ofRingFlag_eq_iff d _ _).mpr (fun i =>
      Module.Grassmannian.ext (by simpa only [Matrix.zero_mul] using hconst i))).trans hP
    have hbase : dualBase ≫ FlagScheme.ofRingFlag K (matrixFlag H hH) =
        FlagScheme.ofRingFlag K (matrixFlag (dualFrame H 0) hH') := by
      rw [FlagScheme.ofRingFlag_baseChange]
      exact congrArg (FlagScheme.ofRingFlag K)
        ((matrixFlag_map H hH (dualFrame_const H ▸ hH')).trans
          (matrixFlag_congr' (dualFrame_const H).symm))
    change z₀ = dualBase ≫ p₀
    rw [← hsame, ← hpH, ← Category.assoc, hbase]
  constructor
  intro a b
  apply Subtype.ext
  apply (cancel_mono I.subschemeι).mp
  exact (hlift a.val a.prop.1 a.prop.2).trans (hlift b.val b.prop.1 b.prop.2).symm

/-- Both partial flag assertions hold on a single nonempty open of complete
reference flags. The closure assertion uses the minimal partial cell indices. -/
theorem schubert_transversality_partial :
    ∃ q : MvPolynomial (ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n))) K, q ≠ 0 ∧
      ∀ x : ι → CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) → K,
        MvPolynomial.aeval (fun a : ι × CellIndex (Fin.revPerm : Equiv.Perm (Fin n)) =>
          x a.1 a.2) q ≠ 0 →
        let G (a : ι) := cellMatrix Fin.revPerm (x a)
        let hG (a : ι) := cellMatrix_isUnit_det Fin.revPerm (x a)
        ∀ d : Fin s → Fin (n + 1),
          (∀ (w : ι → FinPermutation n) (H : Mat K) (hH : IsUnit H.det),
            (∀ a, InTranslatedPartialSchubertCell d (G a) H (hG a) hH (w a)) →
            ∀ m : ι → Mat K, ∃ A : Mat K, ∀ a,
              InTranslatedPartialSchubertCell d (dualFrame (G a) 0) (dualFrame H ((A - m a) * H))
                (dualFrame_isUnit_det _ _ (hG a)) (dualFrame_isUnit_det _ _ hH) (w a)) ∧
          ∀ w : ι → FinPermutation n, (∀ a, PartialSchubertMinimal d (w a)) →
            (∑ a, (partialFlagDimension d - (w a).length)) = partialFlagDimension d →
              let I := translatedPartialSchubertIdeal d G hG w
              IsFinite (I.subschemeι ≫ partialFlagToSpec K d) ∧ IsReduced I.subscheme ∧
                ∀ p : Spec (.of K) ⟶ I.subscheme, p ≫ I.subschemeι ≫ partialFlagToSpec K d = 𝟙 _ →
                  ∃ (H : Mat K) (hH : IsUnit H.det),
                    FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ completeToPartialFlag K d = p ≫
                      I.subschemeι ∧
                      ∀ a, InTranslatedPartialSchubertCell d (G a) H (hG a) hH (w a) := by
  obtain ⟨q, hq, hop⟩ := exists_partial_flag_normal_open (K := K) (n := n) (ι := ι)
  refine ⟨q, hq, fun x hx d => ⟨?_, ?_⟩⟩
  · intro w H hH hmem m
    exact partial_cells_transverse_of_normal d _ _ H hH w hmem
      (hop x hx _ (retained_partial_chain d _)) m
  · intro w hw hdim
    have hn (F : CompleteFlag K n) := hop x hx _ (retained_partial_chain d F)
    obtain ⟨hf, hr⟩ := translatedPartialSchubert_finite_reduced d _ _ w hw hn hdim
    exact ⟨hf, hr, translatedPartialSchubert_point_in_cells d _ _ w hw hn hdim⟩

end Counting
