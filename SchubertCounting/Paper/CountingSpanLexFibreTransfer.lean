module

public import SchubertCounting.Paper.CountingSpanGenericLex
public import SchubertCounting.Paper.CountingSpanChartDescent
public import SchubertCounting.Paper.CountingFormula

/-! # Transporting the lexicographic generic chart fiber -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix MvPolynomial SeriesFields IterPuiseux

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The fixed realization of the geometric generic field in the iterated Puiseux field. -/
noncomputable abbrev genericLexEmbedding (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) :
    GenericTargetClosure n →+* IterPuiseux b :=
  (exists_genericTargetLexEmbedding ω hω).choose

/-- The generic target becomes the monomial target in the lexicographic realization. -/
theorem geometricGenericTarget_map_lex (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) :
    (geometricGenericTarget n).map (genericLexEmbedding ω hω) = valuedTarget ω := by
  ext i j
  rw [Matrix.map_apply]
  by_cases hij : j ≤ i
  · rw [geometricGenericTarget, dite_eq_left hij]
    change (exists_genericTargetLexEmbedding ω hω).choose
      (genericTargetPolynomialMap n (X (LowerPos.mk i j hij))) = _
    rw [(exists_genericTargetLexEmbedding ω hω).choose_spec, aeval_X, valuedTarget,
      dite_eq_left hij]
  · rw [geometricGenericTarget_lower (lt_of_not_ge hij), map_zero, valuedTarget, dite_eq_right hij]

/-- The finite part of the geometric generic valuation is the lexicographic value of the
embedded nonzero element. -/
theorem geometricGenericLexValuation_val0 (ω : LowerPos n → Fin b → ℚ)
    (hω : LinearIndependent ℚ ω) {x : GenericTargetClosure n} (hx : x ≠ 0) :
    val0 (geometricGenericLexValuation ω hω) x =
      toLex (valVec b (genericLexEmbedding ω hω x)) := by
  change (val b (genericLexEmbedding ω hω x)).untopD 0 = _
  rw [val_of_ne_zero b ((map_ne_zero (genericLexEmbedding ω hω)).mpr hx)]
  rfl

/-- The lexicographic realization is a bijection on chart solutions. Surjectivity uses
finite descent to the algebraically closed geometric generic field. -/
noncomputable def genericLexChartEquiv
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hf : Finite {q // ChartSolution a a' z (geometricGenericTarget n) q})
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) :
    {q // ChartSolution a a' z (geometricGenericTarget n) q} ≃
      {q // ChartSolution a a' z (valuedTarget ω) q} := by
  let ψ := genericLexEmbedding ω hω
  let T := geometricGenericTarget n
  let S := {q // ChartSolution a a' z T q}
  let R := {q // ChartSolution a a' z (valuedTarget ω) q}
  have hLower (i j : Fin n) (h : i < j) : T i j = 0 := geometricGenericTarget_lower h
  have hDiag (i : Fin n) : T i i ≠ 0 := geometricGenericTarget_ne_zero le_rfl
  have hTarget : T.map ψ = valuedTarget ω := geometricGenericTarget_map_lex ω hω
  have hVal := isValuedTarget_valuedTarget ω
  have hChart (q : S) : ChartSolution a a' z (valuedTarget ω) (ψ ∘ q.val) := by
    obtain ⟨hn, s, hs⟩ := (chartSolution_iff ha ha' hLower hDiag).mp q.property
    apply (chartSolution_iff ha ha' hVal.1 (fun i => (hVal.2 (LowerPos.mk i i le_rfl)).1)).mpr
    refine ⟨fun i => (map_ne_zero ψ).mpr (hn i), ψ ∘ s, fun e => ?_⟩
    have h := congrArg ψ (hs e)
    rw [ψ.map_mulVec, paramMatrix_map] at h
    exact (congrFun (congrFun hTarget e.row) e.col).symm.trans h
  let F : S → R := fun q => ⟨ψ ∘ q.val, hChart q⟩
  refine Equiv.ofBijective F ⟨fun q r he => ?_, fun q => ?_⟩
  · exact Subtype.ext (funext fun i => ψ.injective (congrFun (congrArg Subtype.val he) i))
  · let _ : Algebra (GenericTargetClosure n) (IterPuiseux b) := ψ.toAlgebra
    have hq : ChartSolution a a' z (T.map (algebraMap (GenericTargetClosure n) (IterPuiseux b)))
        q.val := by
      change ChartSolution a a' z (T.map ψ) q.val
      rw [hTarget]
      exact q.property
    obtain ⟨r, hr, h⟩ := chartSolution_descend ha ha' hLower hDiag hf hq
    exact ⟨⟨r, hr⟩, Subtype.ext (funext h)⟩

/-- The chart equivalence applies the lexicographic realization in each coordinate. -/
theorem genericLexChartEquiv_apply_val
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hf : Finite {q // ChartSolution a a' z (geometricGenericTarget n) q})
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω)
    (q : {q // ChartSolution a a' z (geometricGenericTarget n) q}) :
    (genericLexChartEquiv ha ha' hf ω hω q).val = genericLexEmbedding ω hω ∘ q.val := rfl

/-- The chart equivalence preserves the parameter values of each label. -/
theorem genericLex_card_valueFibre
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hf : Finite {q // ChartSolution a a' z (geometricGenericTarget n) q})
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω)
    (W : Fin (numParams a a' z) → Fin b → ℚ) :
    Nat.card {q // ChartSolution a a' z (geometricGenericTarget n) q ∧
      ∀ i, val0 (geometricGenericLexValuation ω hω) (q i) = toLex (W i)} =
    Nat.card {q // ChartSolution a a' z (valuedTarget ω) q ∧ ∀ i, valVec b (q i) = W i} := by
  let F := genericLexChartEquiv ha ha' hf ω hω
  have h (q : {q // ChartSolution a a' z (geometricGenericTarget n) q}) :
      (∀ i, val0 (geometricGenericLexValuation ω hω) (q.val i) = toLex (W i)) ↔
        ∀ i, valVec b ((F q).val i) = W i := by
    rw [genericLexChartEquiv_apply_val]
    apply forall_congr'
    intro i
    rw [geometricGenericLexValuation_val0 ω hω (q.property.1 i)]
    exact toLex_inj
  exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    ((F.subtypeEquiv h).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)))

end Counting
