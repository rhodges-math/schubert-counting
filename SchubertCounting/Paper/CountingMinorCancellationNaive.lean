module

public import SchubertCounting.Paper.CountingMinorCancellationDelta

/-! # Valuations in Example 5.1 and the termwise minimum

`ν` is a valuation on `K` with values in `Lex (Fin b → ℚ)` and `q = (x, y_1, y_2, y_3)` has the
valuations `Val_ω(L)` of the label (as on `Fib_ω(L)`); `o_p = ω_p`.

* `ex2_parameter_valuations`: the four parameter valuations from (2.37),
  `ν(y_3) - ν(y_1) = ω_42 - ω_43 - ω_32 + ω_33 > 0`, `ω_21 < ν(y_1) + ω_22` and
  `ν(y_1) + ω_42 < ω_41`.
* `termwiseMin`: the least value over the products of an expansion, without collecting like
  terms.
* `ex2_termwise_overestimate`: on `Δ(q)` the termwise minimum is `ν(y_1²y_2²)` while
  `ν(Δ) = ν(y_1y_2²y_3)`; on the numerators `Δ_{43,41}`, `Δ_{43,42}` it is exact; hence both
  coefficients of the equation for `g_43` are overestimated by `ν(y_3) - ν(y_1)`, the true minimum
  in (C2) is `ω_43`, and the termwise one is `ω_43 + ν(y_3) - ν(y_1) > ω_43`.
-/

@[expose] public section

namespace Counting

open Matrix

section Termwise

variable {K Γ : Type*} [Ring K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The least value over a list of terms, taken term by term without collecting like terms. -/
def termwiseMin (ν : AddValuation K (WithTop Γ)) (l : List K) : WithTop Γ :=
  (l.map ν).foldr min ⊤

end Termwise

variable {K : Type*} [Field K] {b : ℕ}

local notation "G" => Lex (Fin b → ℚ)

/-- **The parameter valuations of Example 5.1.** Solving (2.37) gives
`ν(x) = ω_21 - ω_11`, `ν(y_1) = ω_31 - ω_32`, `ν(y_2) = ω_32 - ω_33` and
`ν(y_3) = ν(y_1) - ν(y_2) + ω_42 - ω_43`; by (2.46), `ν(y_3) - ν(y_1) = ω_42 - ω_43 - ω_32 + ω_33
> 0`, `ω_21 < ν(y_1) + ω_22` and `ν(y_1) + ω_42 < ω_41`. -/
theorem ex2_parameter_valuations (ν : AddValuation K (WithTop G)) (ω : LowerPos 4 → Fin b → ℚ)
    (hM : IsStrictMonge ω) (x y₁ y₂ y₃ : K)
    (hV : ∀ i : Fin 4, val0 ν (![x, y₁, y₂, y₃] i) = toLex (ex2ExampleLabel.values ω i)) :
    val0 ν x = toLex (ω ex2Pos21) - toLex (ω ex2Pos11) ∧
      val0 ν y₁ = toLex (ω ex2Pos31) - toLex (ω ex2Pos32) ∧
      val0 ν y₂ = toLex (ω ex2Pos32) - toLex (ω ex2Pos33) ∧
      val0 ν y₃ = val0 ν y₁ - val0 ν y₂ + toLex (ω ex2Pos42) - toLex (ω ex2Pos43) ∧
      val0 ν y₃ - val0 ν y₁ =
        toLex (ω ex2Pos42) - toLex (ω ex2Pos43) - toLex (ω ex2Pos32) + toLex (ω ex2Pos33) ∧
      val0 ν y₁ < val0 ν y₃ ∧ toLex (ω ex2Pos21) < val0 ν y₁ + toLex (ω ex2Pos22) ∧
      val0 ν y₁ + toLex (ω ex2Pos42) < toLex (ω ex2Pos41) := by
  simp only [ex2_example_label_values] at hV
  have h₀ : val0 ν x = toLex (ω ex2Pos21) - toLex (ω ex2Pos11) := hV 0
  have h₁ : val0 ν y₁ = toLex (ω ex2Pos31) - toLex (ω ex2Pos32) := hV 1
  have h₂ : val0 ν y₂ = toLex (ω ex2Pos32) - toLex (ω ex2Pos33) := hV 2
  have h₃ : val0 ν y₃ =
      val0 ν y₁ - val0 ν y₂ + toLex (ω ex2Pos42) - toLex (ω ex2Pos43) := by
    rw [h₁, h₂]
    exact hV 3
  obtain ⟨hL₁, hL₂, hL₃⟩ := ex2_cancellation_monge_orders hM
  refine ⟨h₀, h₁, h₂, h₃, ?_, ?_, ?_, ?_⟩
  · rw [h₃, h₁, h₂]
    abel
  · rw [show val0 ν y₁ = toLex (ex2CancellationValues ω 1) from hV 1,
      show val0 ν y₃ = toLex (ex2CancellationValues ω 3) from hV 3]
    exact hL₁
  · rw [show val0 ν y₁ = toLex (ex2CancellationValues ω 1) from hV 1]
    exact hL₂
  · rw [show val0 ν y₁ = toLex (ex2CancellationValues ω 1) from hV 1]
    exact hL₃

private theorem coe_val0_mul (ν : AddValuation K (WithTop G)) {s t : K} (hs : s ≠ 0)
    (ht : t ≠ 0) : ν (s * t) = ((val0 ν s + val0 ν t : G) : WithTop G) := by
  rw [← val0_mul ν hs ht, coe_val0 ν (mul_ne_zero hs ht)]

/-- **The termwise minimum overestimates in Example 5.1.** In `Δ(q)` the two products of least
valuation are `y_1y_2` and `-y_1y_2`; the termwise minimum assigns `Δ(q)` the valuation
`ν(y_1²y_2²)`, while `ν(Δ(q)) = ν(y_1y_2²y_3) = ν(y_1²y_2²) + (ν(y_3) - ν(y_1))`. In
`Δ_{43,41} = -y_1y_2` and `Δ_{43,42} = -y_1y_2(y_1+y_3)` nothing cancels. So both coefficients
of the equation for `g_43` are overestimated by `ν(y_3) - ν(y_1)`; the minimum of (C2) is `ω_43`,
and the termwise one is `ω_43 + ν(y_3) - ν(y_1) > ω_43`, rejecting the consistent label. -/
theorem ex2_termwise_overestimate (ν : AddValuation K (WithTop G)) (ω : LowerPos 4 → Fin b → ℚ)
    (hM : IsStrictMonge ω) {x y₁ y₂ y₃ : K} (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0)
    (hV : ∀ i : Fin 4, val0 ν (![x, y₁, y₂, y₃] i) = toLex (ex2ExampleLabel.values ω i)) :
    let M := paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]
    let B := M.submatrix (anchorRows ex2Z ex2ExampleLabel) id
    let Δ₁ := (B.updateRow ex2Col42 (M ex2Pos43)).det
    let Δ₂ := (B.updateRow ex2Col43 (M ex2Pos43)).det
    let c₁ := (M * B⁻¹) ex2Pos43 ex2Col42
    let c₂ := (M * B⁻¹) ex2Pos43 ex2Col43
    let TΔ : List K := [y₁ * y₂ * (y₁ * y₂), y₁ * y₂ * (y₃ * y₂), y₁ * y₂ * -(y₁ * y₂)]
    let T₁ : List K := [-(y₁ * y₂)]
    let T₂ : List K := [-(y₁ * y₂) * y₁, -(y₁ * y₂) * y₃]
    let d := val0 ν y₃ - val0 ν y₁
    let n₁ := val0 ν Δ₁ - val0 ν (y₁ ^ 2 * y₂ ^ 2)
    let n₂ := val0 ν Δ₂ - val0 ν (y₁ ^ 2 * y₂ ^ 2)
    TΔ.sum = B.det ∧ T₁.sum = Δ₁ ∧ T₂.sum = Δ₂ ∧
      ν (y₁ * y₂) = ν (-(y₁ * y₂)) ∧ ν (y₁ * y₂) < ν (y₃ * y₂) ∧
      termwiseMin ν TΔ = ν (y₁ ^ 2 * y₂ ^ 2) ∧ ν B.det = ν (y₁ * y₂ ^ 2 * y₃) ∧
      val0 ν (y₁ * y₂ ^ 2 * y₃) = val0 ν (y₁ ^ 2 * y₂ ^ 2) + d ∧
      termwiseMin ν T₁ = ν Δ₁ ∧ termwiseMin ν T₂ = ν Δ₂ ∧
      n₁ = val0 ν c₁ + d ∧ n₂ = val0 ν c₂ + d ∧
      min (val0 ν c₁ + toLex (ω ex2Pos41)) (val0 ν c₂ + toLex (ω ex2Pos42)) =
        toLex (ω ex2Pos43) ∧
      min (n₁ + toLex (ω ex2Pos41)) (n₂ + toLex (ω ex2Pos42)) = toLex (ω ex2Pos43) + d ∧
      toLex (ω ex2Pos43) < toLex (ω ex2Pos43) + d := by
  intro M B Δ₁ Δ₂ c₁ c₂ TΔ T₁ T₂ d n₁ n₂
  obtain ⟨-, -, -, hv₃, -, hlt, -, hL₃⟩ := ex2_parameter_valuations ν ω hM x y₁ y₂ y₃ hV
  obtain ⟨hc₁', hd₁, hΔ₁', hc₂', hd₂, hΔ₂'⟩ := ex2_coeff_43 (x := x) h₁ h₂ h₃
  have hB : B.det = y₁ * y₂ ^ 2 * y₃ := (ex2_anchorDet x y₁ y₂ y₃).2.2
  have hΔ₁ : Δ₁ = -(y₁ * y₂) := hΔ₁'
  have hΔ₂ : Δ₂ = -(y₁ * y₂ * (y₁ + y₃)) := hΔ₂'
  have hc₁ : c₁ = -1 / (y₂ * y₃) := hc₁'.trans hd₁
  have hc₂ : c₂ = -(y₁ + y₃) / (y₂ * y₃) := hc₂'.trans hd₂
  have h₁₂ := mul_ne_zero h₁ h₂
  have h₂₃ := mul_ne_zero h₂ h₃
  -- `ν(y₁ + y₃) = ν(y₁)` since `ν(y₁) < ν(y₃)`.
  have hplus : y₁ + y₃ ≠ 0 ∧ val0 ν (y₁ + y₃) = val0 ν y₁ := by
    have h := val0_sub_of_lt ν h₁ (neg_ne_zero.mpr h₃) (by rwa [val0_neg])
    rwa [sub_neg_eq_add] at h
  have hsq : y₁ ^ 2 * y₂ ^ 2 = y₁ * y₂ * (y₁ * y₂) := by ring
  have hsqv : val0 ν (y₁ ^ 2 * y₂ ^ 2) = val0 ν y₁ + val0 ν y₂ + (val0 ν y₁ + val0 ν y₂) := by
    rw [hsq, val0_mul ν h₁₂ h₁₂, val0_mul ν h₁ h₂]
  have hΔv : val0 ν (y₁ * y₂ ^ 2 * y₃) = val0 ν y₁ + val0 ν y₂ + (val0 ν y₃ + val0 ν y₂) := by
    rw [show y₁ * y₂ ^ 2 * y₃ = y₁ * y₂ * (y₃ * y₂) by ring, val0_mul ν h₁₂ (mul_ne_zero h₃ h₂),
      val0_mul ν h₁ h₂, val0_mul ν h₃ h₂]
  have hlt' : val0 ν y₁ + val0 ν y₂ + (val0 ν y₁ + val0 ν y₂) <
      val0 ν y₁ + val0 ν y₂ + (val0 ν y₃ + val0 ν y₂) :=
    add_lt_add_of_le_of_lt le_rfl (add_lt_add_of_lt_of_le hlt le_rfl)
  have hν12 : ν (y₁ * y₂) < ν (y₃ * y₂) := by
    rw [coe_val0_mul ν h₁ h₂, coe_val0_mul ν h₃ h₂, WithTop.coe_lt_coe]
    exact add_lt_add_of_lt_of_le hlt le_rfl
  have hΔ₁v : val0 ν Δ₁ = val0 ν y₁ + val0 ν y₂ := by rw [hΔ₁, val0_neg, val0_mul ν h₁ h₂]
  have hΔ₂v : val0 ν Δ₂ = val0 ν y₁ + val0 ν y₂ + val0 ν y₁ := by
    rw [hΔ₂, val0_neg, val0_mul ν h₁₂ hplus.1, val0_mul ν h₁ h₂, hplus.2]
  have hc₁v : val0 ν c₁ = -(val0 ν y₂ + val0 ν y₃) := by
    rw [hc₁, val0_div_eq ν (neg_ne_zero.mpr one_ne_zero) h₂₃, val0_neg, val0_one,
      val0_mul ν h₂ h₃, zero_sub]
  have hc₂v : val0 ν c₂ = val0 ν y₁ - (val0 ν y₂ + val0 ν y₃) := by
    rw [hc₂, val0_div_eq ν (neg_ne_zero.mpr hplus.1) h₂₃, val0_neg, hplus.2, val0_mul ν h₂ h₃]
  have htrue₂ : val0 ν c₂ + toLex (ω ex2Pos42) = toLex (ω ex2Pos43) := by
    rw [hc₂v, hv₃]
    abel
  have htrue₁ : toLex (ω ex2Pos43) < val0 ν c₁ + toLex (ω ex2Pos41) := by
    have h := sub_pos.mpr hL₃
    rw [← sub_pos, hc₁v, hv₃]
    convert h using 1
    abel
  have hmin : min (val0 ν c₁ + toLex (ω ex2Pos41)) (val0 ν c₂ + toLex (ω ex2Pos42)) =
      toLex (ω ex2Pos43) := by
    rw [htrue₂]
    exact min_eq_right htrue₁.le
  have e₁ : n₁ + toLex (ω ex2Pos41) = val0 ν c₁ + toLex (ω ex2Pos41) + d := by
    simp only [n₁, d, hΔ₁v, hsqv, hc₁v]
    abel
  have e₂ : n₂ + toLex (ω ex2Pos42) = val0 ν c₂ + toLex (ω ex2Pos42) + d := by
    simp only [n₂, d, hΔ₂v, hsqv, hc₂v]
    abel
  refine ⟨?_, ?_, ?_, (ν.map_neg _).symm, hν12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmin, ?_, ?_⟩
  · simp only [TΔ, List.sum_cons, List.sum_nil, hB]
    ring
  · simp only [T₁, List.sum_cons, List.sum_nil, add_zero]
    exact hΔ₁.symm
  · simp only [T₂, List.sum_cons, List.sum_nil, add_zero]
    rw [hΔ₂]
    ring
  · have e₃ : ν (y₁ * y₂ * (y₁ * y₂)) =
        ((val0 ν y₁ + val0 ν y₂ + (val0 ν y₁ + val0 ν y₂) : G) : WithTop G) := by
      rw [coe_val0_mul ν h₁₂ h₁₂, val0_mul ν h₁ h₂]
    have e₄ : ν (y₁ * y₂ * (y₃ * y₂)) =
        ((val0 ν y₁ + val0 ν y₂ + (val0 ν y₃ + val0 ν y₂) : G) : WithTop G) := by
      rw [coe_val0_mul ν h₁₂ (mul_ne_zero h₃ h₂), val0_mul ν h₁ h₂, val0_mul ν h₃ h₂]
    simp only [termwiseMin, TΔ, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      min_top_right]
    rw [mul_neg, ν.map_neg, e₃, e₄, hsq, e₃, ← WithTop.coe_min, ← WithTop.coe_min,
      WithTop.coe_inj]
    exact min_eq_left (le_min hlt'.le le_rfl)
  · rw [hB]
  · rw [hΔv, hsqv]
    simp only [d]
    abel
  · simp only [termwiseMin, T₁, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      min_top_right]
    rw [hΔ₁]
  · have hΔ₂ne : Δ₂ ≠ 0 := by
      rw [hΔ₂]
      exact neg_ne_zero.mpr (mul_ne_zero h₁₂ hplus.1)
    simp only [termwiseMin, T₂, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      min_top_right]
    rw [coe_val0_mul ν (neg_ne_zero.mpr h₁₂) h₁, coe_val0_mul ν (neg_ne_zero.mpr h₁₂) h₃,
      ← coe_val0 ν hΔ₂ne, hΔ₂v, val0_neg, val0_mul ν h₁ h₂, ← WithTop.coe_min, WithTop.coe_inj]
    exact min_eq_left (add_le_add le_rfl hlt.le)
  · simp only [n₁, d, hΔ₁v, hsqv, hc₁v]
    abel
  · simp only [n₂, d, hΔ₂v, hsqv, hc₂v]
    abel
  · rw [e₁, e₂, min_add_add_right, hmin]
  · exact lt_add_of_pos_right _ (sub_pos.mpr hlt)

end Counting
