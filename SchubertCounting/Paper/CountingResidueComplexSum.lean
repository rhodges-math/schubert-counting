module

public import SchubertCounting.Paper.CountingResidueFormula
public import SchubertCounting.Paper.CountingResidueComplexConsistency
public import SchubertCounting.Paper.CountingSpanGenericLabelCard
public import SchubertCounting.Paper.CountingSpanRealGenericCount

/-! # The complex generic fiber counted by the residue argument -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}
local notation "σ" => Fin (numParams a a' z)

/-- The disjoint-union count for the complex geometric generic fiber uses the
multiplicity-preserving local lift at each label. -/
theorem genericTarget_card_eq_residueFormulaSum
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hdim : Fintype.card (AllowedPos z) + numParams a a' z = numLower n)
    (hdimThird : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a →
      Fintype.card (AllowedPos (Fin.revPerm * a')) +
        numParams a (Fin.revPerm * z) (Fin.revPerm * a') = numLower n)
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) {δ : ℝ}
    (hδ : Transcendental ℚ δ)
    (hReal : ∀ L ∈ consistentLabels a a' z ω, RealLabelConsistent a a' z δ ω L)
    (hRecover : ∀ q : σ → GenericTargetClosure n,
      ChartSolution a a' z (geometricGenericTarget n) q →
      ∃! L, L ∈ consistentLabels a a' z ω ∧
        ∀ i, val0 (geometricGenericValuation (realPriority δ b ∘ ω)) (q i) =
          realPriority δ b (L.values ω i)) :
    Nat.card {q // ChartSolution a a' z (geometricGenericTarget n) q} = formulaSum a a' z ω := by
  classical
  let Ω := realPriority δ b ∘ ω
  let ν := geometricGenericValuation Ω
  let T := geometricGenericTarget n
  let J := ↥(consistentLabels a a' z ω)
  let hL (j : J) := ((mem_consistentLabels a a' z ω).mp j.property).1
  have hInd : LinearIndependent ℚ Ω :=
    hω.map' _ (LinearMap.ker_eq_bot.mpr (realPriority_injective hδ b))
  have hT : IsLowerTri T := fun _ _ h => geometricGenericTarget_lower h
  have hTn (e : LowerPos n) : T e.row e.col ≠ 0 := geometricGenericTarget_ne_zero e.property
  have hTV : (fun e : LowerPos n => val0 ν (T e.row e.col)) = Ω :=
    geometricGenericValuation_target_val0 Ω
  have hRes := geometricGeneric_complexResidue Ω hInd
  have hScale (j : J) (i : σ) : ∃ x : GenericTargetClosure n, x ≠ 0 ∧
      val0 ν x = realPriority δ b (j.val.values ω i) :=
    exists_genericValuation_of_mem_span Ω (realPriority_labelValue_mem_span (hL j) i)
  choose r hr hValues using hScale
  have hCarry (j : J) (e : LowerPos n) :
      val0 ν (T e.row e.col) - val0 ν (T ((j.val).anchor e).row ((j.val).anchor e).col) =
        ∑ i, j.val.row e i • val0 ν (r j i) := by
    by_cases he : j.val.anchor e = e
    · simp only [he, (hL j).row_anchor e he, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero, sub_self]
    · rw [congrFun hTV e, congrFun hTV (j.val.anchor e)]
      change realPriority δ b (ω e) - realPriority δ b (ω (j.val.anchor e)) = _
      rw [← map_sub, ← Label.rowVal_values (hL j) ω he, rowVal, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Int.cast_smul_eq_zsmul, hValues j i]
  have hCons (j : J) : LabelConsistentAt (k := ℂ) ν j.val (hL j) T (r j) :=
    labelConsistentAt_of_realLabelConsistent ν hRes j.val (hL j) T hTn δ hδ ω hω
      (congrFun hTV) (r j) (hr j) (hValues j) (hReal j.val j.property)
  have hRec (q : σ → GenericTargetClosure n) (hq : ChartSolution a a' z T q) :
      ∃! j : J, ∀ i, ν (q i) = ν (r j i) := by
    obtain ⟨L, ⟨hMem, hVal⟩, hUnique⟩ := hRecover q hq
    let j : J := ⟨L, hMem⟩
    have he (l : J) (i : σ) :
        ν (q i) = ν (r l i) ↔ val0 ν (q i) = realPriority δ b (l.val.values ω i) := by
      rw [← coe_val0 ν (hq.1 i), ← coe_val0 ν (hr l i), WithTop.coe_inj, hValues l i]
    exact ⟨j, fun i => (he j i).mpr (hVal i), fun l hl =>
      Subtype.ext (hUnique l.val ⟨l.property, fun i => (he l i).mp (hl i)⟩)⟩
  have hCount := card_chartSolutions_eq_sum_label_weights ν ha ha' hdim hdimThird T hT hTn
    (hTV.symm ▸ hInd) hRes.val_const Subtype.val hL r hr hCarry hCons hRec
  exact hCount.2.trans (Finset.sum_coe_sort _ _)

end Counting
