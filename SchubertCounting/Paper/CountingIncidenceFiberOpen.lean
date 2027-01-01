module

public import SchubertCounting.Paper.CountingIncidenceFiberIso
public import SchubertCounting.Paper.CountingIncidenceDeodharOpen
public import SchubertCounting.Paper.CountingGenericCountOpen
public import SchubertCounting.Paper.CountingSpanChartDescent

/-! # The incidence-count proposition on a nonempty principal open -/

@[expose] public section

namespace Counting.Incidence

open AlgebraicGeometry CategoryTheory FlagVarieties Matrix MvPolynomial BruhatIntervals.TypeA
open Schubert Schubert.Geometry SchubertIntersections BruhatIntervals
open scoped Matrix

noncomputable section

variable {n : ℕ}

section AlgebraPoints

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

/-- The incidence fibre represents unit tuples admitting a supported incidence
source, which is unique over every coefficient algebra. -/
def chartIncidenceAlgebraImagePoints (a a' z : Equiv.Perm (Fin n))
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) k) (hT : IsLowerTri T) :
    (ChartIncidenceAlgebra a a' z T →ₐ[k] A) ≃
      {q : Fin (numParams a a' z) → A // (∀ i, IsUnit (q i)) ∧
        ∃! s : AllowedPos z → A,
          (fun e : LowerPos n => algebraMap k A (T e.row e.col)) = paramMatrix a a' z q *ᵥ s} := by
  let T' := T.map (algebraMap k A)
  have hT' : IsLowerTri T' := isLowerTri_map_hom (algebraMap k A) hT
  exact (chartIncidenceAlgebraPoints a a' z T).trans (Equiv.subtypeEquiv (Equiv.refl _) fun q =>
    and_congr Iff.rfl (chartIncidence_forbidden_iff_image hz hz' hT' q))

end AlgebraPoints

/-- Over the coefficient field, the unique supported source can be expressed
as the ordinary image condition. -/
def chartIncidenceAlgebraFieldImagePoints {K : Type} [Field K]
    (a a' z : Equiv.Perm (Fin n)) (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T) :
    (ChartIncidenceAlgebra a a' z T →ₐ[K] K) ≃
      {q : Fin (numParams a a' z) → K // (∀ i, q i ≠ 0) ∧
        ∃ s : AllowedPos z → K,
          (fun e : LowerPos n => T e.row e.col) = paramMatrix a a' z q *ᵥ s} := by
  refine (chartIncidenceAlgebraImagePoints (A := K) a a' z hz hz' T hT).trans
    (Equiv.subtypeEquiv (Equiv.refl _) fun q => ?_)
  simp only [Algebra.algebraMap_self, RingHom.id_apply, isUnit_iff_ne_zero]
  refine and_congr Iff.rfl ⟨ExistsUnique.exists, ?_⟩
  rintro ⟨s, hs⟩
  refine ⟨s, hs, fun t ht => ?_⟩
  exact paramMatrix_action_injective hz hz' q (ht.symm.trans hs)

variable {k : Type} [Field k] [IsAlgClosed k]
variable (u v w : Equiv.Perm (Fin n))

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "L" => FinPermutation.length (Fin.revPerm : FinPermutation n)
local notation "a" => (Fin.revPerm * u)
local notation "a'" => (Fin.revPerm * v)
local notation "z" => (Fin.revPerm * w)
local notation "Target" => LowerTargetRing n k

private theorem incidencePairCodim_sum
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v) :
    (∑ i : Fin 3, (L - FinPermutation.length (pairSchubertIndices u v w i))) = L := by
  have hb : FinPermutation.length w = FinPermutation.length u + FinPermutation.length v := by
    rwa [← coxeterLength_eq_finLength, ← coxeterLength_eq_finLength, ← coxeterLength_eq_finLength]
  have h₁ := FinPermutation.length_trans_revPerm_add u
  have h₂ := FinPermutation.length_trans_revPerm_add v
  have h₃ := FinPermutation.length_trans_revPerm_add w
  rw [Fin.sum_univ_three]
  change L - FinPermutation.length (u.trans Fin.revPerm) +
    (L - FinPermutation.length (v.trans Fin.revPerm)) + (L - FinPermutation.length w) = L
  omega

private theorem incidencePairCells {K : Type} [Field K] [IsAlgClosed K]
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (T : Mat K) (hU : IsUnit T)
    (hNorm : ∀ F : CompleteFlag K n,
    Function.Surjective (schubertNormalMap F (pairReferenceFlags T hU))) :
    let G := normalizedReferenceMatrices T
    let hG (i : Fin 3) :=
        (Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hU i)
    let P := richardsonPairIdeal u v w T hU
    ∀ p : RichardsonPairPoint u v w T hU,
      ∃ (H : Mat K) (hH : IsUnit H.det),
        p.val ≫ P.subschemeι = FlagScheme.ofRingFlag K (matrixFlag H hH) ∧
          ∀ i, InTranslatedSchubertCell (G i) H (hG i) hH (pairSchubertIndices u v w i) := by
  intro G hG P p
  have hNormal (F : CompleteFlag K n) : Function.Surjective
      (schubertNormalMap F
          (fun i => conormalFrameFlag (G i) ((Matrix.isUnit_iff_isUnit_det _).mpr (hG i)))) := by
    have hFrames :
        (fun i => conormalFrameFlag (G i) ((Matrix.isUnit_iff_isUnit_det _).mpr (hG i))) =
        pairReferenceFlags T hU := funext (normalizedReferenceMatrices_flag T hU)
    exact (congrArg (fun E : Fin 3 → CompleteFlag K n =>
      Function.Surjective (schubertNormalMap F E)) hFrames).mpr (hNorm F)
  exact translatedSchubert_point_in_cells G hG (pairSchubertIndices u v w) hNormal
    (incidencePairCodim_sum u v w hbal) p.val p.property

private theorem lower_target_with_nonvanishing (p : Target) (hp : p ≠ 0) :
    ∃ T : Mat k, IsLowerTri T ∧ aeval (fun e : LowerPos n => T e.row e.col) p ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x : LowerPos n → k, aeval x p ≠ 0 := by
    by_contra! h
    apply hp
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero, ← MvPolynomial.aeval_eq_eval] using h x
  let T : Mat k := (lowerPolynomialMatrix n k).map (aeval x).toRingHom
  have hT : IsLowerTri T := by
    intro i j hij
    change aeval x (if h : j ≤ i then X (LowerPos.mk i j h) else 0) = 0
    rw [dite_eq_right (not_le_of_gt hij), map_zero]
  have hxT : (fun e : LowerPos n => T e.row e.col) = x := by
    funext e
    change aeval x (if h : e.col ≤ e.row then X (LowerPos.mk e.row e.col h) else 0) = x e
    rw [dite_eq_left e.col_le_row]
    exact aeval_X x e
  exact ⟨T, hT, hxT.symm ▸ hx⟩

/-- On one nonempty principal open of lower targets, uniformly over algebraically
closed scalar extensions, the incidence fibre is the normalized pair scheme via
the Deodhar parametrizations. Its scheme is finite and reduced and its image
equations have exactly the Schubert coefficient many torus solutions. -/
theorem exists_open_incidenceFiber_isIso
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w) :
    let hz := bruhatLE_rev_mul_iff.mpr hu
    let hz' := bruhatLE_rev_mul_iff.mpr hv
    ∃ p : Target, p ≠ 0 ∧
      (∃ T : Mat k, IsLowerTri T ∧ IsUnit T ∧ aeval (fun e : LowerPos n => T e.row e.col) p ≠ 0) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] (T : Mat K) (hT : IsLowerTri T),
        aeval (fun e : LowerPos n => T e.row e.col) p ≠ 0 →
        ∃ hU : IsUnit T,
          IsIso (chartIncidenceToRichardson u v w T hT hU hz hz') ∧
          IsFinite (Spec.algebraMap K (ChartIncidenceAlgebra a a' z T)) ∧
          AlgebraicGeometry.IsReduced (chartIncidenceFiber a a' z T) ∧
          Nat.card {q : Fin (numParams a a' z) → K // (∀ i, q i ≠ 0) ∧
            ∃ s : AllowedPos z → K,
              (fun e : LowerPos n => T e.row e.col) = paramMatrix a a' z q *ᵥ s} =
            schubertCoefficient u v w := by
  intro hz hz'
  have hdim := card_allowedPos_add_numParams u v w hbal hz hz'
  obtain ⟨p₁, hp₁, _, hCount⟩ := exists_open_richardsonPair_scheme_count (k := k) u v w hbal
  obtain ⟨p₂, hp₂, hNormal⟩ := exists_lower_reference_open_over (K := k) (n := n)
  obtain ⟨p₃, hp₃, hCharts⟩ := exists_principalOpen_pair_mem_charts (k := k) a a' z hz hz' hdim
  let p := p₁ * (p₂ * p₃)
  have hp : p ≠ 0 := mul_ne_zero hp₁ (mul_ne_zero hp₂ hp₃)
  refine ⟨p, hp, ?_, ?_⟩
  · obtain ⟨T, hT, he⟩ := lower_target_with_nonvanishing p hp
    have he₁ : aeval (fun e : LowerPos n => T e.row e.col) p₁ ≠ 0 :=
      fun h => he (by
        change aeval (fun e : LowerPos n => T e.row e.col) (p₁ * (p₂ * p₃)) = 0
        rw [map_mul, h, zero_mul])
    obtain ⟨hU, -, -, -⟩ := hCount k T hT he₁
    exact ⟨T, hT, hU, he⟩
  · intro K _ _ _ T hT he
    change aeval (fun e : LowerPos n => T e.row e.col) (p₁ * (p₂ * p₃)) ≠ 0 at he
    rw [map_mul, map_mul] at he
    obtain ⟨he₁, he₂₃⟩ := mul_ne_zero_iff.mp he
    obtain ⟨he₂, he₃⟩ := mul_ne_zero_iff.mp he₂₃
    obtain ⟨hU, hFinite, hReduced, hCard⟩ := hCount K T hT he₁
    let P := richardsonPairIdeal u v w T hU
    let y := P.subschemeι ≫ FlagScheme.toSpec K n
    let f := chartIncidenceToRichardson u v w T hT hU hz hz'
    have hDiag : ∀ i, T i i ≠ 0 := by
      have hd := (Matrix.isUnit_iff_isUnit_det _).mp hU
      rw [Matrix.det_of_isLowerTriangular T (fun {i j} h => hT i j h)] at hd
      exact fun i => (IsUnit.prod_univ_iff.mp hd i).ne_zero
    have hCells := incidencePairCells u v w hbal T hU (hNormal K T hU hT he₂)
    have hIso : IsIso f := chartIncidenceToRichardson_isIso u v w T hT hU hz hz'
      hFinite hReduced hDiag hCells (hCharts K T hT he₃)
    let : IsIso f := hIso
    let : IsFinite y := hFinite
    let : AlgebraicGeometry.IsReduced P.subscheme := hReduced
    have hChartReduced : AlgebraicGeometry.IsReduced
        (Spec (.of (ChartIncidenceAlgebra a a' z T))) :=
      @isReduced_of_isOpenImmersion _ _ f (IsOpenImmersion.of_isIso f) hReduced
    refine ⟨hU, hIso, ?_, hChartReduced, ?_⟩
    · change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (ChartIncidenceAlgebra a a' z T))))
      rw [← chartIncidenceToRichardson_toSpec u v w T hT hU hz hz']
      exact inferInstanceAs (IsFinite (f ≫ y))
    · let e := chartIncidenceAlgebraFieldImagePoints a a' z hz hz' T hT
      let d := chartIncidenceAlgebraEquivPairPoint u v w T hT hU hz hz' hIso
      exact (Nat.card_congr (e.symm.trans d)).trans hCard

end

end Counting.Incidence
