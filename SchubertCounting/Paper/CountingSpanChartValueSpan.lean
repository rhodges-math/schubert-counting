module

public import SchubertCounting.Paper.CountingSpanChartIndependent
public import SchubertCounting.Paper.CountingFormulaSetup

/-! # The combined chart list spans only target values -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA Matrix

variable {n : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The values of the combined chart parameter list are independent and lie in the rational
span of the target values. -/
theorem chartSolution_valueSpan (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {u v w : Equiv.Perm (Fin n)} (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (ha : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * u))
    (ha' : (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * w) (Fin.revPerm * v))
    {g : Matrix (Fin n) (Fin n) K}
    (hl : ∀ i j, i < j → g i j = 0) (hn : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos n => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos n => ψ (val0 ν (g e.row e.col))))
    {q : Fin (numParams (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w)) → K}
    (hq : ChartSolution (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) g q) :
    LinearIndependent ℚ (fun i => ψ (val0 ν (q i))) ∧
      Set.range (fun i => ψ (val0 ν (q i))) ⊆
        Submodule.span ℚ (Set.range fun e : LowerPos n => ψ (val0 ν (g e.row e.col))) := by
  obtain ⟨hqz, B, hB, he⟩ := hq
  let a := Fin.revPerm * u
  let a' := Fin.revPerm * v
  let z := Fin.revPerm * w
  let d := paramCount a z
  let e := paramCount a' z
  let q' : Fin (d + e) → K := q
  let x (i : Fin d) := q' (Fin.castLE (Nat.le_add_right d e) i)
  let y (i : Fin e) := q' (Fin.natAdd d i)
  have hx (i : Fin d) : x i ≠ 0 := hqz _
  have hy (i : Fin e) : y i ≠ 0 := hqz _
  have hxe : extendParams x = xPart d q' := by
    funext i
    by_cases hi' : i < d
    · have hi'' : i < d + e := hi'.trans_le (Nat.le_add_right d e)
      simp [extendParams, xPart, hi', hi'', x]
    · simp [extendParams, xPart, hi']
  have hye : extendParams y = yPart d q' := by
    funext i
    by_cases hi' : i < e
    · have hi'' : d + i < d + e := Nat.add_lt_add_left hi' d
      simp [extendParams, yPart, hi', hi'', y]
    · have hi'' : ¬ d + i < d + e := by omega
      simp [extendParams, yPart, hi', hi'']
  have hE : g * chartMatrix a' z (extendParams y) = chartMatrix a z (extendParams x) * B := by
    rw [hxe, hye]
    exact he
  let P (i : Fin (d + e)) := ψ (val0 ν (q' i))
  let S := Submodule.span ℚ (Set.range fun e : LowerPos n => ψ (val0 ν (g e.row e.col)))
  have hPart : Sum.elim (fun i => ψ (val0 ν (x i))) (fun i => ψ (val0 ν (y i))) =
      P ∘ finSumFinEquiv := by
    funext i
    cases i <;> rfl
  have hInd := chart_values_jointly_independent ν ψ hbal ha ha' hl hn hm hi hx hy hB hE
  obtain ⟨hX, hY⟩ := chart_values_in_target_span ν ψ hbal ha ha' hl hn hm hi hx hy hB hE
  have hMem (i : Fin d ⊕ Fin e) :
      Sum.elim (fun i => ψ (val0 ν (x i))) (fun i => ψ (val0 ν (y i))) i ∈ S := by
    cases i with
    | inl i => exact hX i
    | inr i => exact hY i
  rw [hPart] at hInd hMem
  have hP : (P ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm = P := by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  constructor
  · change LinearIndependent ℚ P
    have h := hInd.comp finSumFinEquiv.symm finSumFinEquiv.symm.injective
    rwa [hP] at h
  · rintro v' ⟨j, rfl⟩
    change P j ∈ S
    exact (congrFun hP j) ▸ hMem (finSumFinEquiv.symm j)

end Counting
