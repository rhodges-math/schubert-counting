module

public import SchubertCounting.Paper.CountingCyclicValuedSolutions
public import SchubertCounting.Paper.CountingSpanLexFibreBound
public import SchubertCounting.Paper.CountingSpanFormulaReal
public import SchubertCounting.Paper.CountingSpanChartDescent

/-! # The size of every label fiber of a valued target -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA SchubertIntersections SeriesFields IterPuiseux

variable {n b : ℕ} (u v w : Equiv.Perm (Fin n))

local notation "a" => (Fin.revPerm * u)
local notation "aRight" => (Fin.revPerm * v)
local notation "z" => (Fin.revPerm * w)
local notation "ℓ" => numParams a aRight z

/-- The determinant counts a label fiber at any target with its prescribed
independent Monge values. -/
theorem valuedTarget_card_lexLabel
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    {ω : LowerPos n → Fin b → ℚ} {g : Matrix (Fin n) (Fin n) (IterPuiseux b)}
    (hg : IsValuedTarget ω g) (hω : LinearIndependent ℚ ω) (hm : IsStrictMonge ω)
    {L : Label n ℓ} (hL : L ∈ consistentLabels a aRight z ω) :
    Nat.card {q : Fin ℓ → IterPuiseux b // ChartSolution a aRight z g q ∧
      ∀ i, valVec b (q i) = L.values ω i} = L.weight := by
  classical
  let S := {q : Fin ℓ → IterPuiseux b // ChartSolution a aRight z g q}
  let J := ↥(consistentLabels a aRight z ω)
  have ha := bruhatLE_rev_mul_iff.mpr hu
  have ha' := bruhatLE_rev_mul_iff.mpr hv
  have hCount := pairCount_of_valuedTarget u v w hbal hg hω hu hv
  let _ : Finite S := finite_chartSolution_of_solutionClasses ha ha' hCount.1
  have hTotal : Nat.card S = formulaSum a aRight z ω :=
    (card_chartSolution ha ha' hCount).trans
        (schubertCoefficient_eq_formulaSum_real u v w hbal hu hv ω hω hm)
  have hUnique (q : S) :=
    chartSolution_unique_label_of_target u v w hbal hg hω hm ha ha' q.property
  have hExists (q : S) : ∃ j : J, ∀ i, valVec b (q.val i) = j.val.values ω i := by
    obtain ⟨j, hj, -⟩ := hUnique q
    exact ⟨⟨j, hj.1⟩, hj.2⟩
  choose label hLabel using hExists
  have hFiber (q : S) (j : J) : label q = j ↔ ∀ i, valVec b (q.val i) = j.val.values ω i := by
    constructor
    · rintro rfl
      exact hLabel q
    · intro h
      obtain ⟨L₀, _, hUniq⟩ := hUnique q
      exact Subtype.ext ((hUniq (label q).val ⟨(label q).property, hLabel q⟩).trans
        (hUniq j.val ⟨j.property, h⟩).symm)
  let equiv (j : J) : {q // label q = j} ≃
      {q : Fin ℓ → IterPuiseux b // ChartSolution a aRight z g q ∧ ∀ i, valVec b (q i) =
          j.val.values ω i} :=
    { toFun := fun q => ⟨q.val.val, q.val.property, (hFiber q.val j).mp q.property⟩
      invFun := fun q => ⟨⟨q.val, q.property.1⟩, (hFiber _ j).mpr q.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBound (j : J) : Nat.card {q // label q = j} ≤ j.val.weight := by
    obtain ⟨hj, hj'⟩ := (mem_consistentLabels a aRight z ω).mp j.property
    rw [Nat.card_congr (equiv j)]
    exact card_lexLabelSolutions_le hj hj' hg ha ha' hω
  have hSum : ∑ j : J, Nat.card {q // label q = j} = ∑ j : J, j.val.weight := by
    have h := Nat.card_congr (Equiv.sigmaFiberEquiv label)
    rw [Nat.card_sigma] at h
    exact h.trans (hTotal.trans (Finset.sum_coe_sort _ _).symm)
  let j : J := ⟨L, hL⟩
  rw [← Nat.card_congr (equiv j)]
  apply le_antisymm (hBound j)
  by_contra! hlt
  have h : (∑ j : J, Nat.card {q // label q = j}) < ∑ j : J, j.val.weight :=
    Finset.sum_lt_sum (fun i _ => hBound i) ⟨j, Finset.mem_univ _, hlt⟩
  exact (lt_irrefl _) (hSum ▸ h)

end Counting
