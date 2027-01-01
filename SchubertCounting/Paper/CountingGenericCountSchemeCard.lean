module

public import SchubertCounting.Paper.CountingGenericCountAllFields
public import SchubertCounting.Paper.CountingGenericCountSchemeCells
public import SchubertCounting.SchubertIntersections.SchubertRankContainment

/-! # Rational points of the finite reduced normalized intersection -/

@[expose] public section

namespace Counting

open AlgebraicGeometry FlagVarieties Schubert SchubertIntersections CategoryTheory
    BruhatIntervals.TypeA Matrix
open scoped Matrix

variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)

omit [IsAlgClosed K] in
private theorem cellFlag_point_mem_closure (w : Equiv.Perm (Fin n)) (x : CellIndex w → K) :
    FlagScheme.ofRingFlag K (cellFlag w x) (IsLocalRing.closedPoint K) ∈
        (schubertVariety K n w).support := by
  obtain ⟨b, hbdet, hb, hgb, hflag⟩ := cellFlag_eq_upper_perm w x
  let c := borelPointOfMatrix K b hbdet hb
  let y := Spec.map (CommRingCat.ofHom c.toRingHom)
  have hy : y ≫ schubertOrbitMap K n w = FlagScheme.ofRingFlag K (cellFlag w x) := by
    change Spec.map (CommRingCat.ofHom c.toRingHom) ≫ schubertOrbitMap K n w = _
    rw [schubertOrbitMap_point]
    have heq : (borelMatrix K n).map c * permMatrix (A := K) n w =
        b * (w.symm.toPEquiv.toMatrix : Mat K) := by
      change (borelMatrix K n).map (borelPointOfMatrix K b hbdet hb) * permMatrix (A := K) n w = _
      rw [borelMatrix_map_borelPointOfMatrix]
      rfl
    exact congrArg (FlagScheme.ofRingFlag K) ((matrixFlag_congr' heq).trans hflag.symm)
  rw [← hy]
  change (schubertOrbitMap K n w) (y (IsLocalRing.closedPoint K)) ∈ _
  exact (schubertOrbitMap K n w).range_subset_ker_support ⟨_, rfl⟩

/-- A flag in all translated cells gives a point of the corresponding
scheme-theoretic intersection. -/
theorem exists_translatedSchubert_point_of_cells {ι : Type} (G : ι → Mat K)
    (hG : ∀ i, IsUnit (G i).det) (d : ι → Equiv.Perm (Fin n)) (H : Mat K) (hH : IsUnit H.det)
    (hCells : ∀ i, InTranslatedSchubertCell (G i) H (hG i) hH (d i)) :
    let I := translatedSchubertIdeal G hG d
    ∃ p : Spec (.of K) ⟶ I.subscheme,
      p ≫ I.subschemeι ≫ FlagScheme.toSpec K n = 𝟙 _ ∧
      p ≫ I.subschemeι = FlagScheme.ofRingFlag K (matrixFlag H hH) := by
  let I := translatedSchubertIdeal G hG d
  let y := FlagScheme.ofRingFlag K (matrixFlag H hH)
  have hy : y ≫ FlagScheme.toSpec K n = 𝟙 _ := by
    rw [FlagScheme.ofRingFlag_toSpec, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hmem : y (IsLocalRing.closedPoint K) ∈ I.support := by
    change y (IsLocalRing.closedPoint K) ∈ (translatedSchubertIdeal G hG d).support
    rw [translatedSchubertIdeal, Scheme.IdealSheafData.support_iSup]
    apply TopologicalSpace.Closeds.mem_iInf.mpr
    intro i
    rw [Scheme.IdealSheafData.support_comap]
    let f := flagMatrixTranslation (G i)⁻¹ (Matrix.isUnit_nonsing_inv_det _ (hG i))
    change (y ≫ f) (IsLocalRing.closedPoint K) ∈ (schubertVariety K n (d i)).support
    obtain ⟨x, hx⟩ := hCells i
    have hMove : y ≫ f = FlagScheme.ofRingFlag K (cellFlag (d i) x) := by
      change FlagScheme.ofRingFlag K (matrixFlag H hH) ≫ f = _
      rw [hx]
      refine (flagMatrixTranslation_point _ _ _ _).trans (congrArg (FlagScheme.ofRingFlag K) ?_)
      apply matrixFlag_congr'
      have hId : ((G i)⁻¹).map (algebraMap K K) = (G i)⁻¹ := by ext; rfl
      rw [hId, Matrix.nonsing_inv_mul_cancel_left _ _ (hG i)]
    rw [hMove]
    exact cellFlag_point_mem_closure (d i) x
  have hrange : y (IsLocalRing.closedPoint K) ∈ Set.range I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hmem
  exact exists_point_lift_of_mem_range (I.subschemeι ≫ FlagScheme.toSpec K n)
    (FlagScheme.toSpec K n) I.subschemeι rfl y hy hrange

omit [IsAlgClosed K] in
private theorem pair_frame_isUnit_det {σ : Equiv.Perm (Fin n)} {F : Mat K}
    (hF : InUpperOrbit σ F) : IsUnit F.det := by
  obtain ⟨b, c, hb, hc, rfl⟩ := hF
  have hp : IsUnit (permBlock σ : Mat K).det := Matrix.isUnit_det_of_left_inverse
    (B := permBlock σ⁻¹) (by rw [permBlock_mul, inv_mul_cancel, permBlock_one])
  rw [Matrix.det_mul, Matrix.det_mul]
  exact ((upperBorel_det_isUnit hb).mul hp).mul (upperBorel_det_isUnit hc)

omit [IsAlgClosed K] in
private theorem sameFlagPair_of_same_firstFlag {a a' z : Equiv.Perm (Fin n)} {T F G F' G' : Mat K}
    (hT : IsUnit T.det) (hF : IsUnit F.det) (hF' : IsUnit F'.det)
    (h : IsPairSolution a a' z T F G) (h' : IsPairSolution a a' z T F' G')
    (he : matrixFlag F hF = matrixFlag F' hF') : SameFlagPair (F, G) (F', G') := by
  obtain ⟨d, hd, hd'⟩ := upper_change_of_same_matrixFlag hF hF' he
  obtain ⟨b, hb, hb'⟩ := h.2.2
  obtain ⟨c, hc, hc'⟩ := h'.2.2
  obtain ⟨ci, hci, -, hcci⟩ := hc.exists_inv
  refine ⟨⟨d, hd, hd'⟩, ⟨b * d * ci, (hb.mul hd).mul hci, ?_⟩⟩
  change G' = G * (b * d * ci)
  have hG : T * G' = F' * ci := by rw [hc', Matrix.mul_assoc, hcci, Matrix.mul_one]
  have hEq : T * G' = T * (G * (b * d * ci)) := by
    rw [hG, hd', hb']
    simp only [Matrix.mul_assoc]
  have hEq' := congrArg (fun X => T⁻¹ * X) hEq
  simpa only [Matrix.nonsing_inv_mul_cancel_left T _ hT] using hEq'

variable {k : Type} [Field k] [IsAlgClosed k] [Algebra k K]

/-- For algebraically independent lower target entries over any algebraically
closed coefficient field, the balanced pair scheme is finite and reduced with
exactly the Schubert coefficient many rational points. -/
theorem generic_richardsonPair_scheme_count (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (T : Mat K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col)) :
    let hU : IsUnit T := lowerTarget_isUnit T hT (fun i => hAlg.ne_zero (LowerPos.mk i i le_rfl))
    let I := richardsonPairIdeal u v w T hU
    IsFinite (I.subschemeι ≫ FlagScheme.toSpec K n) ∧ IsReduced I.subscheme ∧
      Nat.card {p : Spec (.of K) ⟶ I.subscheme //
        p ≫ I.subschemeι ≫ FlagScheme.toSpec K n = 𝟙 _} = schubertCoefficient u v w := by
  classical
  let hU : IsUnit T := lowerTarget_isUnit T hT (fun i => hAlg.ne_zero (LowerPos.mk i i le_rfl))
  let hUd := (Matrix.isUnit_iff_isUnit_det _).mp hU
  let G := normalizedReferenceMatrices T
  let hG (i : Fin 3) :=
      (Matrix.isUnit_iff_isUnit_det _).mp (normalizedReferenceMatrices_isUnit T hU i)
  let d := pairSchubertIndices u v w
  let I := richardsonPairIdeal u v w T hU
  let Q := {p : Spec (.of K) ⟶ I.subscheme // p ≫ I.subschemeι ≫ FlagScheme.toSpec K n = 𝟙 _}
  obtain ⟨hFin, hRed, hCell⟩ := generic_richardsonPair_finite_reduced u v w hbal T hT hAlg
  obtain ⟨⟨S, hS, hDist, hCovers⟩, -⟩ :=
      pairCount_of_algebraicIndependent_target u v w hbal T hT hAlg
  let hDet (i) := pair_frame_isUnit_det (hS i).1.1
  have hPt (i) :
      ∃ p : Q, p.val ≫ I.subschemeι = FlagScheme.ofRingFlag K (matrixFlag (S i).1 (hDet i)) := by
    have h := normalized_cells_of_isPairSolution u v w T _ _ hU (hDet i) (hS i)
    obtain ⟨p, hp, he⟩ := exists_translatedSchubert_point_of_cells G hG d (S i).1 (hDet i) h
    exact ⟨⟨p, hp⟩, he⟩
  choose f hf using hPt
  have heq (x y : Q) (e : x.val ≫ I.subschemeι = y.val ≫ I.subschemeι) : x = y :=
    Subtype.ext ((cancel_mono I.subschemeι).mp e)
  have hI : Function.Injective f := by
    intro i j he
    apply hDist i j
    have hp : (f i).val ≫ I.subschemeι = FlagScheme.ofRingFlag K (matrixFlag (S j).1 (hDet j)) := by
      rw [he]
      exact hf j
    have h := FlagScheme.ofRingFlag_injective (R := K) ((hf i).symm.trans hp)
    exact sameFlagPair_of_same_firstFlag hUd (hDet i) (hDet j) (hS i) (hS j) h
  have hSurj : Function.Surjective f := by
    intro p
    obtain ⟨H, hH, hP, hC⟩ := hCell p.val p.property
    have hPair := isPairSolution_of_normalized_cells u v w T H hU hT
      (fun i => hAlg.ne_zero (LowerPos.mk i i le_rfl)) hH hC
    obtain ⟨i, ⟨B, hB, eB⟩, -⟩ := hCovers H (T⁻¹ * H) hPair
    have hDetB : IsUnit ((S i).1 * B).det := by
      rw [Matrix.det_mul]
      exact (hDet i).mul (upperBorel_det_isUnit hB)
    have hFlag : matrixFlag H hH = matrixFlag (S i).1 (hDet i) :=
      (matrixFlag_congr' eB).trans
          (matrixFlag_mul_of_upper _ _ _ hDetB (upperBorel_det_isUnit hB) hB.1)
    exact
        ⟨i, heq _ _ ((hf i).trans ((congrArg (FlagScheme.ofRingFlag K) hFlag).symm.trans hP.symm))⟩
  exact ⟨hFin, hRed, (Nat.card_congr (Equiv.ofBijective f ⟨hI, hSurj⟩).symm).trans (Nat.card_fin _)⟩

end Counting

