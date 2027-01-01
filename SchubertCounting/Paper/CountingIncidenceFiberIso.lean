module

public import SchubertCounting.Paper.CountingIncidenceFiberMono
public import SchubertCounting.Paper.CountingIncidenceFiniteTarget
public import SchubertCounting.Paper.CountingGenericCountOpenGeometry
public import SchubertCounting.Paper.CountingCyclicChartPairs

/-! # The isomorphism when the two Deodhar charts cover the pair locus -/

@[expose] public section

namespace Counting.Incidence

open AlgebraicGeometry CategoryTheory FlagVarieties Matrix BruhatIntervals.TypeA
    SchubertIntersections
open scoped Matrix

noncomputable section

variable {n : ℕ} {K : Type} [Field K] [IsAlgClosed K]
variable (u v w : Equiv.Perm (Fin n)) (T : Matrix (Fin n) (Fin n) K)
variable (hT : IsLowerTri T) (hU : IsUnit T)

local notation "a" => (Fin.revPerm * u)
local notation "a'" => (Fin.revPerm * v)
local notation "z" => (Fin.revPerm * w)
local notation "IncAlg" => ChartIncidenceAlgebra a a' z T
local notation "P" => richardsonPairIdeal u v w T hU
local notation "G" => normalizedReferenceMatrices T
local notation "hG" => (fun i => Iff.mp (Matrix.isUnit_iff_isUnit_det (G i))
  (normalizedReferenceMatrices_isUnit T hU i))

/-- When every normalized cell intersection flag is in the two Deodhar charts,
the morphism of incidence and Richardson pair schemes is an isomorphism. -/
theorem chartIncidenceToRichardson_isIso
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hFinite : IsFinite ((P).subschemeι ≫ FlagScheme.toSpec K n))
    (hReduced : AlgebraicGeometry.IsReduced (P).subscheme)
    (hDiag : ∀ i, T i i ≠ 0)
    (hCells : ∀ p : RichardsonPairPoint u v w T hU,
      ∃ (H : Matrix (Fin n) (Fin n) K) (hH : IsUnit H.det),
        p.val ≫ (P).subschemeι = FlagScheme.ofRingFlag K (matrixFlag H hH) ∧
          ∀ i, InTranslatedSchubertCell (G i) H (hG i) hH (pairSchubertIndices u v w i))
    (hCharts : ∀ F H, IsPairSolution a a' z T F H →
      ∃ x y : ℕ → K, (∀ j, x j ≠ 0) ∧ (∀ j, y j ≠ 0) ∧
        SameFlagPair (chartMatrix a z x, chartMatrix a' z y) (F, H)) :
    IsIso (chartIncidenceToRichardson u v w T hT hU hz hz') := by
  let f := chartIncidenceToRichardson u v w T hT hU hz hz'
  let y := (P).subschemeι ≫ FlagScheme.toSpec K n
  let : Mono f := chartIncidenceToRichardson_mono u v w T hT hU hz hz'
  let : IsFinite y := hFinite
  let : AlgebraicGeometry.IsReduced (P).subscheme := hReduced
  apply isIso_of_mono_finite_reduced_fieldPoints f y
  intro p hp
  obtain ⟨H, hH, hFlag, hCell⟩ := hCells ⟨p, hp⟩
  have hPair := isPairSolution_of_normalized_cells u v w T H hU hT hDiag hH hCell
  obtain ⟨x, y, hx, hy, hCharts'⟩ := hCharts H (T⁻¹ * H) hPair
  obtain ⟨q, hq, hChange, -⟩ := exists_chartSolution_of_flagPair hz hz' hPair hx hy hCharts'
  obtain ⟨b, hb, hHb⟩ := hChange
  let xq := xPart (paramCount a z) q
  change chartMatrix a z xq = H * b at hHb
  let hDet := (Matrix.isUnit_iff_isUnit_det _).mp hU
  let e := chartIncidenceAlgebraFieldPoints a a' z hz hz' T hT hDet
  let φ : IncAlg →ₐ[K] K := e.symm ⟨q, hq⟩
  have hφ : (chartIncidenceAlgebraPoints (k := K) (S := K) a a' z T φ).val = q :=
    congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), (cancel_mono (P).subschemeι).mp ?_⟩
  have hDetq : IsUnit (chartMatrix a z xq).det := chartMatrix_det_isUnit hz xq
  have hDetHb : IsUnit (H * b).det := by
    rw [Matrix.det_mul]
    exact hH.mul (upperBorel_det_isUnit hb)
  have hFirst : matrixFlag (chartMatrix a z xq) hDetq = matrixFlag H hH :=
    (matrixFlag_congr' hHb (hg' := hDetHb)).trans
      (matrixFlag_mul_of_upper H b hH hDetHb (upperBorel_det_isUnit hb) hb.1)
  have hMorphism := chartIncidenceToRichardson_affinePoint u v w T hT hU hz hz' φ
  rw [hφ] at hMorphism
  exact (Category.assoc _ _ _).trans (hMorphism.trans
    ((congrArg (FlagScheme.ofRingFlag K) hFirst).trans hFlag.symm))

omit [IsAlgClosed K] in
/-- On a fibre with the exact scheme isomorphism, the rational Richardson
points are in bijection with the incidence algebra's points. -/
def chartIncidenceAlgebraEquivPairPoint
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hf : IsIso (chartIncidenceToRichardson u v w T hT hU hz hz')) :
    (IncAlg →ₐ[K] K) ≃ RichardsonPairPoint u v w T hU := by
  let f := chartIncidenceToRichardson u v w T hT hU hz hz'
  let y := (P).subschemeι ≫ FlagScheme.toSpec K n
  letI : IsIso f := hf
  have hBase : f ≫ y = Spec.algebraMap K IncAlg :=
    chartIncidenceToRichardson_toSpec u v w T hT hU hz hz'
  have hBaseInv : inv f ≫ Spec.algebraMap K IncAlg = y := by
    rw [← hBase, IsIso.inv_hom_id_assoc]
  have hId : Spec.algebraMap K K = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  refine (Spec.homEquivAlgHom (R := K) (A := IncAlg) (B := K)).symm.trans
    { toFun := fun p => ⟨p.val ≫ f, by rw [Category.assoc, hBase, p.property, hId]⟩
      invFun := fun p => ⟨p.val ≫ inv f, by rw [Category.assoc, hBaseInv, p.property, hId]⟩
      left_inv :=
          fun p => Subtype.ext (by simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id])
      right_inv :=
          fun p => Subtype.ext (by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]) }

end

end Counting.Incidence
