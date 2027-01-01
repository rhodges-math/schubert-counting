module

public import SchubertCounting.Paper.CountingGenericCountLabelTransfer
public import SchubertCounting.Paper.CountingGenericCountModel
public import SchubertCounting.Paper.CountingResidueComplexFormula
public import SchubertCounting.Paper.CountingCyclicChartPairs
public import SchubertCounting.Paper.CountingMembershipVanish

/-! # The generic Richardson pair count in arbitrary characteristic -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix SchubertIntersections

variable {n : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]
variable (u v w : Equiv.Perm (Fin n))
local notation "α" => (Fin.revPerm * u)
local notation "α′" => (Fin.revPerm * v)
local notation "ζ" => (Fin.revPerm * w)
local notation "Sln" T => {q // ChartSolution α α′ ζ T q}

omit [Field K] [Algebra k K] [IsAlgClosed K] in
private theorem genericChartTarget_card (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
          (hu : (permutationCoxeterSystem n).BruhatLE u w)
          (hv : (permutationCoxeterSystem n).BruhatLE v w) :
    Finite (Sln (genericChartTarget n k)) ∧
      Nat.card (Sln (genericChartTarget n k)) = schubertCoefficient u v w := by
  let ω := stdWeight (n := n)
  have hω : LinearIndependent ℚ ω := linearIndependent_stdWeight
  have hm : IsStrictMonge ω := isStrictMonge_stdWeight
  obtain ⟨δ, -, hδ, hM, hCompat, -⟩ := exists_realLabelPriority (a := α) (a' := α′) (z := ζ) ω hm
  let U := realPriority δ (numLower n) ∘ ω
  have hI : LinearIndependent ℚ U :=
      hω.map' _ (LinearMap.ker_eq_bot.mpr (realPriority_injective hδ _))
  let T := genericChartTarget n k
  obtain ⟨ν, ht, hc⟩ := exists_genericChartValuation n k U
  have hT := genericChartTarget_isLowerTri n k
  have hTn := genericChartTarget_nonzero n k
  have hEq := valuationConsistentLabels_eq_of_priority u v w hbal hu hv ν T hTn
    hc δ ω hω hδ hM ht (fun L hL => hCompat L (mem_labelCandidates hL.row_bound))
  have hCount := card_chartSolutions_eq_weights_of_monge ν u v w hbal hu hv T hT hTn
    (ht.symm ▸ hI) (ht.symm ▸ hM) hc
  refine ⟨hCount.1, hCount.2.trans ?_⟩
  rw [hEq]
  exact (schubertCoefficient_eq_residueFormulaSum u v w hbal hu hv ω hω hm).symm

/-- The full chart fiber of a balanced pair problem over an algebraically
independent lower target is finite with cardinality the Schubert coefficient,
in every characteristic. -/
theorem card_chartSolutions_eq_coeff_of_algIndep
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
          (hu : (permutationCoxeterSystem n).BruhatLE u w)
          (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col)) :
    Finite (Sln T) ∧ Nat.card (Sln T) = schubertCoefficient u v w := by
  have hCount := genericChartTarget_card (k := k) u v w hbal hu hv
  let e :=
      genericChartTargetEquiv (bruhatLE_rev_mul_iff.mpr hu)
      (bruhatLE_rev_mul_iff.mpr hv) T hT hAlg hCount.1
  exact ⟨@Finite.of_equiv _ _ hCount.1 e, (Nat.card_congr e.symm).trans hCount.2⟩

/-- The pairs of flags for a balanced triple at an algebraically independent
lower target are enumerated by exactly the Schubert coefficient many chart
solutions. The enumeration holds over algebraically closed fields of every characteristic. -/
theorem pairCount_of_algebraicIndependent_target (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hAlg : AlgebraicIndependent k (fun e : LowerPos n => T e.row e.col)) :
    PairCount α α′ ζ T (schubertCoefficient u v w) := by
  by_cases h : (permutationCoxeterSystem n).BruhatLE u w ∧ (permutationCoxeterSystem n).BruhatLE v w
  · obtain ⟨hu, hv⟩ := h
    have hz := bruhatLE_rev_mul_iff.mpr hu
    have hz' := bruhatLE_rev_mul_iff.mpr hv
    have hdim := card_allowedPos_add_numParams u v w hbal hz hz'
    have hCover (F G) (hs : IsPairSolution α α′ ζ T F G) :=
      pairSolution_mem_charts hz hz' hdim hT hAlg hs
    obtain ⟨hfin, hcard⟩ :=
      card_chartSolutions_eq_coeff_of_algIndep u v w hbal hu hv T hT hAlg
    let _ : Finite (Sln T) := hfin
    let e : (Sln T) ≃ Fin (schubertCoefficient u v w) := Finite.equivFinOfCardEq hcard
    let p (i : Fin (schubertCoefficient u v w)) := chartFlagPair α α′ ζ (e.symm i).val
    refine
        ⟨⟨p, fun i => isPairSolution_of_chartSolution hz hz' (e.symm i).property, ?_, ?_⟩, hCover⟩
    · intro i j hij
      apply e.symm.injective
      exact Subtype.ext
          (chartFlagPair_params_eq hz hz' (e.symm i).property.1 (e.symm j).property.1 hij)
    · intro F G hs
      obtain ⟨x, y, hx, hy, hxy⟩ := hCover F G hs
      obtain ⟨q, hq, hp⟩ := exists_chartSolution_of_flagPair hz hz' hs hx hy hxy
      refine ⟨e ⟨q, hq⟩, ?_⟩
      change SameFlagPair (chartFlagPair α α′ ζ (e.symm (e ⟨q, hq⟩)).val) (F, G)
      rw [e.symm_apply_apply]
      exact hp.symm
  · have hnone (F G) (hs : IsPairSolution α α′ ζ T F G) : False :=
      h ⟨bruhatLE_rev_mul_iff.mp (bruhatLE_of_inRichardson hs.1),
        bruhatLE_rev_mul_iff.mp (bruhatLE_of_inRichardson hs.2.1)⟩
    rw [schubertCoefficient_eq_zero_of_not_le u v w hbal h]
    exact ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun F G hs => (hnone F G hs).elim⟩,
      fun F G hs => (hnone F G hs).elim⟩

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

/-- At an independently valued strictly Monge target, the residue-lift label
weights sum to the Schubert coefficient over every coefficient field. -/
theorem schubertCoefficient_eq_weights_any_field
    (ν : AddValuation K (WithTop Γ)) (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
          (hu : (permutationCoxeterSystem n).BruhatLE u w)
          (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (T : Matrix (Fin n) (Fin n) K) (hT : IsLowerTri T)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    schubertCoefficient u v w =
      ∑ L ∈ valuationConsistentLabels (a := α) (a' := α′) (z := ζ) (k := k) ν T, L.weight := by
  have hAlg :=
      algebraicIndependent_of_indep_values ν
      (fun e : LowerPos n => T e.row e.col) hTn hConst hω
  exact schubertCoefficient_eq_weights_of_monge ν u v w hbal hu hv T hT hTn hω hm hConst
    (pairCount_of_algebraicIndependent_target u v w hbal T hT hAlg)

end Counting

