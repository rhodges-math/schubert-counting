module

public import SchubertCounting.Paper.CountingValueLatticeSolutionEmbeddings
public import SchubertCounting.Paper.CountingResidueScalarRigidity
public import SchubertCounting.Paper.CountingGenericCountAllFields
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Separability of the solution field -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {k K : Type} [Field k] [Field K] [Algebra k K]

local notation "Q" => Fin (numParams a a' z)

private def derivationDualNumberMap {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra F K]
    (φ : E →ₐ[F] K) (d : Derivation F E E) : E →ₐ[F] DualNumber K where
  toFun t := ⟨φ t, φ (d t)⟩
  map_zero' := TrivSqZeroExt.ext (map_zero φ) (by
    change φ (d 0) = 0
    rw [map_zero d, map_zero])
  map_one' := TrivSqZeroExt.ext (map_one φ) (by
    change φ (d 1) = 0
    rw [d.map_one_eq_zero, map_zero])
  map_add' r s := TrivSqZeroExt.ext (map_add φ r s) (by
    change φ (d (r + s)) = φ (d r) + φ (d s)
    rw [map_add d, map_add])
  map_mul' r s := TrivSqZeroExt.ext (map_mul φ r s) (by
    change φ (d (r * s)) = φ r * φ (d s) + φ (d r) * φ s
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mul_comm (φ s)])
  commutes' t := TrivSqZeroExt.ext (φ.commutes t) (by
    change φ (d (algebraMap F E t)) = 0
    rw [d.map_algebraMap, map_zero])

/-- Transversality eliminates every fixed-target derivation of the solution field. -/
theorem solutionField_derivation_eq_zero [PerfectField k] [Infinite k]
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hdimThird : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col))
    (q : Q → K) (hq : ChartSolution a a' z T q)
    (d : Derivation (solutionBaseField k T) (solutionCoordinateField k T q)
      (solutionCoordinateField k T q)) :
    d = 0 := by
  let F := solutionBaseField k T
  let E := solutionCoordinateField k T q
  let φ : E →ₐ[F] DualNumber K := derivationDualNumberMap E.val d
  let liftQ := φ ∘ solutionFieldParameter k T q
  have hTd (i : Fin n) : T i i ≠ 0 := hAlg.ne_zero (LowerPos.mk i i le_rfl)
  obtain ⟨s, hs⟩ := solutionField_incidence (k := k) ha ha' T hT hTd q hq
  obtain ⟨p, hp, hpT, hpX, hpY⟩ :=
    exists_scalarChartPoint_pairInjective ha ha' hdim hdimThird hT hAlg hq
  have hLiftInc (e : LowerPos n) :
      algebraMap K (DualNumber K) (T e.row e.col) =
        (paramMatrix a a' z liftQ *ᵥ (φ ∘ s)) e := by
    have h := congrArg φ.toRingHom (hs e)
    rw [φ.toRingHom.map_mulVec, paramMatrix_map] at h
    exact (φ.commutes (solutionBaseCoordinate k T e)).symm.trans h
  obtain ⟨b, hb, he⟩ := chart_pair_of_param_rows ha ha'
    (T := T.map (algebraMap K (DualNumber K))) (q := liftQ)
    (fun i j hij => by simp [hT i j hij])
    (fun i => ((isUnit_iff_ne_zero.mpr (hTd i)).map (algebraMap K (DualNumber K)))) hLiftInc
  have hSnd := fixed_scalar_pair_lift_snd_zero ha T q p hp hpT hpX hpY liftQ
    (fun _ => rfl) b hb he
  let f₀ := (IsScalarTower.toAlgHom F K (DualNumber K)).comp E.val
  have hφ : φ = f₀ := by
    apply IntermediateField.adjoin_algHom_ext F
    rintro _ ⟨i, rfl⟩
    apply TrivSqZeroExt.ext
    · rfl
    · exact hSnd i
  apply Derivation.ext
  intro t
  apply E.val.injective
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hφ t)

/-- The generic solution field is separable in every characteristic. -/
theorem solutionField_isSeparable [PerfectField k] [Infinite k]
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hdimThird : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col))
    (q : Q → K) (hq : ChartSolution a a' z T q) :
    Algebra.IsSeparable (solutionBaseField k T) (solutionCoordinateField k T q) := by
  let F := solutionBaseField k T
  let E := solutionCoordinateField k T q
  have : Module.Finite F E := solutionField_finite ha ha' hdim T hT hAlg q hq
  apply (Algebra.FormallyUnramified.iff_isSeparable F E).mp
  refine ⟨⟨fun x y => ?_⟩⟩
  by_contra hxy
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_ne_zero E (sub_ne_zero.mpr hxy)
  let e := KaehlerDifferential.linearMapEquivDerivation F E (M := E)
  have h := solutionField_derivation_eq_zero ha ha' hdim hdimThird T hT hAlg q hq (e r)
  exact hr (by rw [e.injective (h.trans (map_zero e).symm), LinearMap.zero_apply])

/-- Evaluation on a fixed chart solution identifies the embeddings with all chart solutions.
The extension is finite separable of degree the Schubert coefficient. -/
theorem generic_solution_field_embeddings [IsAlgClosed k] [IsAlgClosed K]
    (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col))
    (q : Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)) → K)
    (hq : ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T q) :
    let F := solutionBaseField k T
    let E := solutionCoordinateField k T q
    Module.Finite F E ∧ Algebra.IsSeparable F E ∧ Module.finrank F E =
      SchubertIntersections.schubertCoefficient u v w ∧
      ∃ η : (E →ₐ[F] K) ≃
        {r // ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) T r},
        ∀ φ i, (η φ).val i = φ (solutionFieldParameter k T q i) := by
  let F := solutionBaseField k T
  let E := solutionCoordinateField k T q
  have ha := bruhatLE_rev_mul_iff.mpr hu
  have ha' := bruhatLE_rev_mul_iff.mpr hv
  have hd := card_allowedPos_add_numParams u v w hbal ha ha'
  have hThird := card_allowedPos_add_numParams_third u v w hbal hv
  have hFin : Module.Finite F E := solutionField_finite ha ha' hd T hT hAlg q hq
  have hSep : Algebra.IsSeparable F E := solutionField_isSeparable ha ha' hd hThird T hT hAlg q hq
  obtain ⟨η, hη⟩ := exists_solutionField_embedding_equiv ha ha' hd T hT hAlg q hq
  have hCount :=
    card_chartSolutions_eq_coeff_of_algIndep u v w hbal hu hv T hT hAlg
  refine ⟨hFin, hSep, ?_, η, hη⟩
  have hDeg := (Field.finSepDegree_eq_finrank_iff F E).mpr hSep
  rw [← hDeg, Field.finSepDegree_eq_of_isAlgClosed F E K]
  exact (Nat.card_congr η).trans hCount.2

end Counting
