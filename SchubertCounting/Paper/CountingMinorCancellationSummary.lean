module

public import SchubertCounting.Paper.CountingMinorCancellationNaive
public import SchubertCounting.Paper.CountingMinorCancellationConsistency

/-! # Example 5.1

* `ex_minor_cancellation_termwise`: **Example 5.1.** The label with exponent matrix `𝓔` has weight
  one, anchor set `{11, 22, 31, 41, 42, 44}` and is consistent; `Δ(q) = y_1y_2²y_3`; the
  coefficient of `g_42` in the equation for `g_43` is `-(y_1+y_3)/(y_2y_3)`; the minimum in (C2)
  for `p = 43` is `ω_43`, while the termwise minimum gives `ω_43 + ν(y_3) - ν(y_1) > ω_43`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {K : Type*} [Field K] {b : ℕ}

/-- **Example 5.1.** For every independent strictly Monge `ω`: the label `L` with the displayed
exponent matrix has weight one, anchor set `𝒜 = {11, 22, 31, 41, 42, 44}` and is consistent.
At parameters `q` with `ν(q) = Val_ω(L)`, `Δ(q) = det Inc_𝒜(q) = y_1y_2²y_3`, the coefficient
of `g_42` in the equation for `g_43` is `Δ_{43,42}/Δ = -(y_1+y_3)/(y_2y_3)`, the minimum in (C2)
for `p = 43` is `ω_43`, and the termwise minimum over the products of the expansions gives
`ω_43 + ν(y_3) - ν(y_1) > ω_43`. -/
theorem ex_minor_cancellation_termwise (ω : LowerPos 4 → Fin b → ℚ) (hω : LinearIndependent ℚ ω)
    (hM : IsStrictMonge ω) (ν : AddValuation K (WithTop (Lex (Fin b → ℚ))))
    {x y₁ y₂ y₃ : K} (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0)
    (hV : ∀ i : Fin 4, val0 ν (![x, y₁, y₂, y₃] i) = toLex (ex2ExampleLabel.values ω i)) :
    let M := paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]
    let B := M.submatrix (anchorRows ex2Z ex2ExampleLabel) id
    let c₁ := (M * B⁻¹) ex2Pos43 ex2Col42
    let c₂ := (M * B⁻¹) ex2Pos43 ex2Col43
    let d := val0 ν y₃ - val0 ν y₁
    let n₁ := val0 ν (B.updateRow ex2Col42 (M ex2Pos43)).det - val0 ν (y₁ ^ 2 * y₂ ^ 2)
    let n₂ := val0 ν (B.updateRow ex2Col43 (M ex2Pos43)).det - val0 ν (y₁ ^ 2 * y₂ ^ 2)
    ex2ExampleLabel.exponentMatrix =
        (!![1, 0, 0, 0; 0, -1, 0, 0; 0, -1, -1, 0; 0, 1, -1, -1] : Matrix (Fin 4) (Fin 4) ℤ) ∧
      ex2ExampleLabel.weight = 1 ∧
      (∀ p, ex2ExampleLabel.anchor p = p ↔ p = ex2Pos11 ∨ p = ex2Pos22 ∨ p = ex2Pos31 ∨
        p = ex2Pos41 ∨ p = ex2Pos42 ∨ p = ex2Pos44) ∧
      IsConsistent ex2A ex2A' ex2Z ω ex2ChartLabel ∧
      B.det = y₁ * y₂ ^ 2 * y₃ ∧ c₂ = -(y₁ + y₃) / (y₂ * y₃) ∧
      min (val0 ν c₁ + toLex (ω ex2Pos41)) (val0 ν c₂ + toLex (ω ex2Pos42)) =
        toLex (ω ex2Pos43) ∧
      min (n₁ + toLex (ω ex2Pos41)) (n₂ + toLex (ω ex2Pos42)) = toLex (ω ex2Pos43) + d ∧
      toLex (ω ex2Pos43) < toLex (ω ex2Pos43) + d := by
  intro M B c₁ c₂ d n₁ n₂
  obtain ⟨-, -, -, hc₂, hd₂, -⟩ := ex2_coeff_43 (x := x) h₁ h₂ h₃
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmin, hnaive, hlt⟩ :=
    ex2_termwise_overestimate ν ω hM h₁ h₂ h₃ hV
  exact ⟨ex2_example_exponentMatrix, ex2_example_label_weight, ex2_example_anchor_positions,
    isConsistent_ex2ChartLabel_of_monge ω hω hM, (ex2_anchorDet x y₁ y₂ y₃).2.2,
    hc₂.trans hd₂, hmin, hnaive, hlt⟩

end Counting
