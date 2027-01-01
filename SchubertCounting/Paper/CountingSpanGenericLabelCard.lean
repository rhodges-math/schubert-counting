module

public import SchubertCounting.Paper.CountingSpanRealLabelFibre
public import SchubertCounting.Paper.CountingSpanValueRealization
public import SchubertCounting.Paper.CountingSpanGenericClosureResidue

/-! # Fibers of labels in the real-valued geometric generic chart -/

@[expose] public section

namespace Counting

open Matrix MvPolynomial UniformSpace BruhatIntervals.TypeA

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {ω : LowerPos n → Fin b → ℚ} {δ : ℝ}
variable {L : Label n (numParams a a' z)}

local notation "σ" => Fin (numParams a a' z)

/-- The label values belong to the span of the target weights after translating the
lexicographic priority into the reals. -/
theorem realPriority_labelValue_mem_span (hL : L.IsLabel z) (i : σ) :
    realPriority δ b (L.values ω i) ∈
      Submodule.span ℚ (Set.range (realPriority δ b ∘ ω)) := by
  classical
  rw [Label.values, dite_eq_left hL.card_nonAnchor, map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul, Label.anchorDiff, map_sub]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.subset_span (Set.mem_range_self _)) (Submodule.subset_span (Set.mem_range_self _)))

/-- Every consistent label has the asserted number of points over the real-valued
geometric generic target field. -/
theorem geometricGenericTarget_card_realLabel
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hf : Finite {x // ChartSolution a a' z (geometricGenericTarget n) x})
    (hL : L.IsLabel z) (hA : IsConsistent a a' z ω L) (hω : LinearIndependent ℚ ω)
    (hδ : Transcendental ℚ δ)
    (hReal : RealLabelConsistent a a' z δ ω L)
    (hcompare : ∀ p ∈ labelTestPolynomials a a' z L, ∀ m ∈ p.support,
      toLex (polyVec (L.values ω) p) < toLex (expVal (L.values ω) m) →
        realPriority δ b (polyVec (L.values ω) p) < realPriority δ b (expVal (L.values ω) m)) :
    Nat.card {x : σ → GenericTargetClosure n // ChartSolution a a' z (geometricGenericTarget n) x ∧
      ∀ i, val0 (geometricGenericValuation (realPriority δ b ∘ ω)) (x i) =
        realPriority δ b (L.values ω i)} = L.weight := by
  classical
  let Ω := realPriority δ b ∘ ω
  let K := GenericTargetClosure n
  let ν := geometricGenericValuation Ω
  have hi : LinearIndependent ℚ Ω :=
    hω.map' _ (LinearMap.ker_eq_bot.mpr (realPriority_injective hδ b))
  have hv := geometricGeneric_complexResidue Ω hi
  have hScale (i : σ) : ∃ x : K, x ≠ 0 ∧ val0 ν x = realPriority δ b (L.values ω i) :=
    exists_genericValuation_of_mem_span Ω (realPriority_labelValue_mem_span hL i)
  choose q hq hvals using hScale
  obtain ⟨S⟩ := exists_realLabelScaling hv hL hω hA.1 hq hvals hcompare
  let B : RealLabelEquations (a := a) (a' := a') (z := z) hv δ ω L (geometricGenericTarget n) q :=
    ⟨S, hL, hReal, geometricGenericValuation_target Ω⟩
  let _ := RealHensel.valueNormedField ν
  let _ := RealHensel.valueNormedField_isUltrametric ν
  let _ : IsUltrametricDist (Completion K) := RealHensel.completion_isUltrametric
  let _ : ContinuousConstSMul ℂ K := ⟨fun c => by
    simp only [Algebra.smul_def]
    exact (continuous_const : Continuous (fun _ : K => algebraMap ℂ K c)).mul
      (continuous_id : Continuous (id : K → K))⟩
  let _ : UniformContinuousConstSMul ℂ K := uniformContinuousConstSMul_of_continuousConstSMul ℂ K
  have hNorm (x : K) :
      ‖algebraMap K (Completion K) x‖ = RealHensel.valueNorm ν x :=
    RealHensel.norm_completion_coe ν x
  have hCard := B.card_realLabelValueFibre hNorm ha ha'
    (fun _ _ h => geometricGenericTarget_lower h)
    (fun _ => geometricGenericTarget_ne_zero le_rfl) hf hA hω hq
  simpa only [RealLabelValueFibre, hvals, Label.weight, Ω, ν] using hCard

end Counting
