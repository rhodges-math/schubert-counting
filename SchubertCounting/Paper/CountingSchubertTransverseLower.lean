module

public import SchubertCounting.Paper.CountingSchubertTransverseNormalize
public import SchubertCounting.Paper.CountingIndependenceMap

/-! # Transverse Richardson pairs at algebraically independent lower matrices -/

@[expose] public section

namespace Counting

open Schubert.Geometry FlagVarieties FlagVarieties.Foundations
open BruhatIntervals BruhatIntervals.TypeA MvPolynomial
open scoped Matrix

universe v

variable {K : Type*} [Field K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Idx" => Fin 3 × Fin n × Fin n

private noncomputable def lowerVariableMatrix (K : Type*) [CommRing K] :
    Mat (MvPolynomial (LowerPos n) K) :=
  fun r c => if h : c ≤ r then X (LowerPos.mk r c h) else 0

private theorem lowerVariableMatrix_map {L : Type*} [Field L] [Algebra K L]
    (T : Mat L) (hT : IsLowerTri T) :
    (lowerVariableMatrix K).map
      (aeval (R := K) (fun e : LowerPos n => T e.row e.col)).toRingHom = T := by
  ext r c
  rw [Matrix.map_apply]
  by_cases h : c ≤ r
  · simp only [lowerVariableMatrix, h, dite_true]
    exact aeval_X (fun e : LowerPos n => T e.row e.col) (LowerPos.mk r c h)
  · simp only [lowerVariableMatrix, h, dite_false, map_zero]
    exact (hT r c (not_le.mp h)).symm

private noncomputable def lowerTriplePolynomial (H : Mat K) (B : Fin 3 → Mat K)
    (q : MvPolynomial Idx K) : MvPolynomial (LowerPos n) K :=
  aeval (fun p : Idx => normalizedTripleFrames (H.map C) (fun a => (B a).map C)
    (lowerVariableMatrix K) p.1 p.2.1 p.2.2) q

private theorem lowerTriplePolynomial_eval {L : Type*} [Field L] [Algebra K L]
    (H : Mat K) (B : Fin 3 → Mat K) (q : MvPolynomial Idx K) (T : Mat L)
    (hl : IsLowerTri T) :
    aeval (fun e : LowerPos n => T e.row e.col) (lowerTriplePolynomial H B q) =
      aeval (fun p : Idx => normalizedTripleFrames (H.map (algebraMap K L))
        (fun a => (B a).map (algebraMap K L)) T p.1 p.2.1 p.2.2) q := by
  let f := aeval (R := K) (fun e : LowerPos n => T e.row e.col)
  have hc (M : Mat K) : (M.map C).map f.toRingHom = M.map (algebraMap K L) := by
    ext r c
    exact aeval_C _ _
  have href (a : Fin 3) :
      (normalizedReferenceMatrices (lowerVariableMatrix K) a).map f.toRingHom =
        normalizedReferenceMatrices T a := by
    fin_cases a
    · change (1 : Mat (MvPolynomial (LowerPos n) K)).map f.toRingHom = 1
      exact Matrix.map_one _ (map_zero f.toRingHom) (map_one f.toRingHom)
    · exact lowerVariableMatrix_map T hl
    · exact permBlock_map_hom f.toRingHom _
  unfold lowerTriplePolynomial
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext p
  change ((normalizedTripleFrames (H.map C) (fun a => (B a).map C)
      (lowerVariableMatrix K) p.1).map f.toRingHom) p.2.1 p.2.2 = _
  rw [normalizedTripleFrames, Matrix.map_mul, Matrix.map_mul, hc, hc, href]
  rfl

private theorem normalizedTripleFrames_flag {L : Type*} [Field L]
    (H : Mat L) (B : Fin 3 → Mat L) (T : Mat L)
    (hH : IsUnit H) (hB : ∀ a, IsUnit (B a)) (hb : ∀ a, (B a).IsUpperTriangular)
    (hT : IsUnit T) (a : Fin 3) :
    conormalFrameFlag (normalizedTripleFrames H B T a)
      ((hH.mul (normalizedReferenceMatrices_isUnit T hT a)).mul (hB a)) =
      FieldFlags.transport (pairReferenceFlags T hT a) (H.toLinearEquiv' hH.invertible) := by
  let G := normalizedReferenceMatrices T a
  have hG : IsUnit G := normalizedReferenceMatrices_isUnit T hT a
  have h₁ : conormalFrameFlag (H * G * B a) ((hH.mul hG).mul (hB a)) =
      conormalFrameFlag (H * G) (hH.mul hG) := by
    apply congrArg RingFlag.toFieldFlag
    exact matrixFlag_mul_of_upper (H * G) (B a) _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hB a)) (hb a)
  exact h₁.trans ((conormal_frame_mul_transport H G hH hG).trans
    (congrArg (fun E => FieldFlags.transport E (H.toLinearEquiv' hH.invertible))
      (normalizedReferenceMatrices_flag T hT a)))

/-- There is a single nonvanishing condition on the lower entries ensuring transversality
for the standard, moving and opposite reference flags over every scalar extension. -/
theorem exists_lower_reference_open_over [PerfectField K] [Infinite K] :
    ∃ p : MvPolynomial (LowerPos n) K, p ≠ 0 ∧
      ∀ (L : Type v) [Field L] [Algebra K L] (T : Mat L) (hT : IsUnit T), IsLowerTri T →
        aeval (fun e : LowerPos n => T e.row e.col) p ≠ 0 →
        ∀ F : CompleteFlag L n,
          Function.Surjective (schubertNormalMap F (pairReferenceFlags T hT)) := by
  obtain ⟨q, hq, hopen⟩ := exists_schubert_normal_open_over (K := K) (ι := Fin 3) (n := n)
  obtain ⟨H, B, T₀, hH, hB, -, hl₀, hq₀⟩ := exists_normalized_frame_in_open q hq
  let p := lowerTriplePolynomial H B q
  have hp : p ≠ 0 := by
    intro h
    apply hq₀
    have e := lowerTriplePolynomial_eval (L := K) H B q T₀ hl₀
    change aeval (fun e : LowerPos n => T₀ e.row e.col) p = _ at e
    have hid (M : Mat K) : M.map (algebraMap K K) = M := by
      ext r c
      rfl
    simpa only [h, map_zero, hid] using e.symm
  refine ⟨p, hp, ?_⟩
  intro L _ _ T hT hl he F
  let f := algebraMap K L
  let H' := H.map f
  let B' (a : Fin 3) := (B a).map f
  let G (a : Fin 3) := normalizedTripleFrames H' B' T a
  have hH' : IsUnit H' := hH.map f.mapMatrix
  have hB' (a : Fin 3) : IsUnit (B' a) := (hB a).1.map f.mapMatrix
  have hb' (a : Fin 3) : (B' a).IsUpperTriangular := by
    intro i j hij
    change f (B a i j) = 0
    rw [(hB a).2 hij, map_zero]
  have hG (a : Fin 3) : IsUnit (G a) :=
    (hH'.mul (normalizedReferenceMatrices_isUnit T hT a)).mul (hB' a)
  have e := lowerTriplePolynomial_eval H B q T hl
  have hq' : aeval (fun i : Idx => G i.1 i.2.1 i.2.2) q ≠ 0 := e ▸ he
  let E := pairReferenceFlags T hT
  let F' := FieldFlags.transport F (H'.toLinearEquiv' hH'.invertible)
  have hflags : (fun a => conormalFrameFlag (G a) (hG a)) =
      fun a => FieldFlags.transport (E a) (H'.toLinearEquiv' hH'.invertible) :=
    funext (normalizedTripleFrames_flag H' B' T hH' hB' hb' hT)
  have hnorm := hopen L G hG hq' F'
  apply schubert_normal_surj_of_transport (H'.toLinearEquiv' hH'.invertible)
  exact (congrArg (fun E' : Fin 3 → CompleteFlag L n =>
    Function.Surjective (schubertNormalMap F' E')) hflags).mp hnorm

/-- Algebraically independent lower entries give the transverse normal map over the
field containing the target and the intersection flag. -/
theorem schubert_normal_surj_of_indep_lower [PerfectField K] [Infinite K]
    {L : Type v} [Field L] [Algebra K L] (T : Mat L) (hT : IsUnit T)
    (hl : IsLowerTri T) (hind : AlgebraicIndependent K (fun e : LowerPos n => T e.row e.col))
    (F : CompleteFlag L n) :
    Function.Surjective (schubertNormalMap F (pairReferenceFlags T hT)) := by
  obtain ⟨p, hp, h⟩ := exists_lower_reference_open_over (K := K) (n := n)
  exact h L T hT hl (fun hz => hp (hind (hz.trans (map_zero _).symm))) F

/-- At a generic lower target, every point of the balanced Richardson pair chart has
an invertible differential from the pair parameters to their transverse equations. -/
theorem pair_tangent_iso_of_independent_lower [PerfectField K] [Infinite K]
    {L : Type v} [Field L] [Algebra K L] {a a' z : Equiv.Perm (Fin n)}
    (p : ChartPoint L n 1 a a' z) (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hind : AlgebraicIndependent K
      (fun e : LowerPos n => scalarBlockMatrix p.T e.row e.col)) : PairTangentIso p := by
  obtain ⟨gAi, -, hAi⟩ := factorProd_exists_inv (insertionWord a) (scanChoices a z) p.x
  have hF : IsUnit p.gA := IsUnit.of_mul_eq_one gAi hAi
  let T := scalarBlockMatrix p.T
  have hl (i j : Fin n) (hij : i < j) : T i j = 0 :=
    congrArg (fun b : Matrix (Fin 1) (Fin 1) L => b 0 0) (p.lower i j hij)
  have hn (i : Fin n) : T i i ≠ 0 := by
    intro h
    let e := LowerPos.mk i i le_rfl
    apply X_ne_zero (R := K) e
    exact hind (by rw [aeval_X]; exact h.trans (map_zero _).symm)
  have hT : IsUnit T := by
    apply (Matrix.isUnit_iff_isUnit_det T).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isLowerTriangular T (fun {i j} hij => hl i j hij)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  exact pair_tangent_iso_of_normal p hz hz' (hF.map scalarBlockMatrix) hT
    hdim (schubert_normal_surj_of_indep_lower T hT hl hind _)

end Counting
