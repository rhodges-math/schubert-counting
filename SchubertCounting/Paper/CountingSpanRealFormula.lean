module

public import SchubertCounting.Paper.CountingSpanGenericLabelCard
public import SchubertCounting.Paper.CountingSpanRealGenericCount

/-! # Summing the real chart fibers over consistent labels -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial Finset

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}

local notation "σ" => Fin (numParams a a' z)

/-- The chart count is the formula sum when each chart point determines its label through
the translated values. -/
theorem genericTarget_card_eq_formulaSum
    (ha : (permutationCoxeterSystem n).BruhatLE z a)
    (ha' : (permutationCoxeterSystem n).BruhatLE z a')
    (hf : Finite {x // ChartSolution a a' z (geometricGenericTarget n) x})
    (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω) {δ : ℝ}
    (hδ : Transcendental ℚ δ)
    (hReal : ∀ L ∈ consistentLabels a a' z ω, RealLabelConsistent a a' z δ ω L)
    (hCompare : ∀ L ∈ consistentLabels a a' z ω, ∀ p ∈ labelTestPolynomials a a' z L,
      ∀ m ∈ p.support, toLex (polyVec (L.values ω) p) < toLex (expVal (L.values ω) m) →
        realPriority δ b (polyVec (L.values ω) p) < realPriority δ b (expVal (L.values ω) m))
    (hRecover : ∀ x : σ → GenericTargetClosure n,
      ChartSolution a a' z (geometricGenericTarget n) x →
      ∃! L, L ∈ consistentLabels a a' z ω ∧
        ∀ i, val0 (geometricGenericValuation (realPriority δ b ∘ ω)) (x i) =
          realPriority δ b (L.values ω i)) :
    Nat.card {x // ChartSolution a a' z (geometricGenericTarget n) x} = formulaSum a a' z ω := by
  classical
  let ν := geometricGenericValuation (realPriority δ b ∘ ω)
  let S := {x // ChartSolution a a' z (geometricGenericTarget n) x}
  let J := ↥(consistentLabels a a' z ω)
  have hEx (x : S) : ∃ L : J, ∀ i, val0 ν (x.val i) = realPriority δ b (L.val.values ω i) := by
    obtain ⟨L, ⟨hL, hvals⟩, -⟩ := hRecover x.val x.property
    exact ⟨⟨L, hL⟩, hvals⟩
  choose lab hLab using hEx
  have hLab' (x : S) (L : J) :
      lab x = L ↔ ∀ i, val0 ν (x.val i) = realPriority δ b (L.val.values ω i) := by
    constructor
    · rintro rfl
      exact hLab x
    · intro hVal
      obtain ⟨W, -, hW⟩ := hRecover x.val x.property
      exact Subtype.ext ((hW (lab x).val ⟨(lab x).property, hLab x⟩).trans
        (hW L.val ⟨L.property, hVal⟩).symm)
  have hCard (L : J) : Nat.card {x // lab x = L} = L.val.weight := by
    obtain ⟨hL, hA⟩ := (mem_consistentLabels a a' z ω).mp L.property
    rw [← geometricGenericTarget_card_realLabel ha ha' hf hL hA hω hδ
      (hReal _ L.property) (hCompare _ L.property)]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.val.val, x.val.property, (hLab' x.val L).mp x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, (hLab' _ L).mpr x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hFin (L : J) : Finite {x // lab x = L} := Subtype.finite
  change Nat.card S = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv lab), Nat.card_sigma]
  calc
    ∑ L : J, Nat.card {x // lab x = L} = ∑ L : J, L.val.weight :=
      Finset.sum_congr rfl fun L _ => hCard L
    _ = formulaSum a a' z ω := Finset.sum_coe_sort _ _

end Counting
