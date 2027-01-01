module

public import SchubertCounting.Paper.CountingLabelExampleData
public import SchubertCounting.Paper.CountingBlockChartFiber
public import SchubertCounting.Paper.CountingValueLatticePrescribedFiber
public import SchubertCounting.Paper.CountingResidueLabelNecessary
public import SchubertCounting.BruhatIntervals.Permutations.RankCriterion

/-! # The label fiber contains parameters failing the incidence equations -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

variable {K : Type} [Field K]

/-- The two parameters of the three-by-three chart, in the prescribed order. -/
def ex1ExampleParams (x y : K) : Fin (numParams ex1A ex1A' ex1Z) → K :=
  fun i => if i.val = 0 then x else y

private theorem ex1_bruhat_a : (permutationCoxeterSystem 3).BruhatLE ex1Z ex1A := by
  rw [permutation_bruhat_iff_ranks]
  decide

private theorem ex1_bruhat_b : (permutationCoxeterSystem 3).BruhatLE ex1Z ex1A' := by
  rw [permutation_bruhat_iff_ranks]
  decide

private theorem ex1_shearInv (q : ℕ → K) : shearXInv ex1A ex1Z q = shear 2 0 (-q 0) := by
  have hw : insertionWord ex1A = [(0 : Fin 2), 1] := by decide
  have hc : scanChoices ex1A ex1Z = [true, false] := by decide
  rw [shearXInv, hw, hc]
  simp only [shearListInv, one_mul]
  congr 1

private theorem ex1_exampleParams_ne {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (i : Fin (numParams ex1A ex1A' ex1Z)) : ex1ExampleParams x y i ≠ 0 := by
  unfold ex1ExampleParams
  split_ifs <;> assumption

/-- The two displayed equations of the first example characterize the
chart solutions at nonzero parameters. -/
theorem ex1_chart_solution_iff (T : Matrix (Fin 3) (Fin 3) K) (hT : IsLowerTri T)
    (hd : ∀ i, T i i ≠ 0) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ChartSolution ex1A ex1A' ex1Z T (ex1ExampleParams x y) ↔
      T 2 0 = x * T 0 0 ∧ T 2 1 = -y * T 2 2 := by
  refine (chartSolution_iff_inverseShear_upper ex1_bruhat_a ex1_bruhat_b hT hd
    (ex1ExampleParams x y)).trans ?_
  rw [ex1_shearInv, shearX_ex1b]
  let S := shear 2 0 (-x) * T * shear 2 1 y
  change ((∀ i, ex1ExampleParams x y i ≠ 0) ∧ ∀ i j, j < i → S (ex1Z i) (ex1Z j) = 0) ↔ _
  have h01 : S 0 1 = 0 := by
    simp [S, shear, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_three,
      hT 0 1 (by decide), hT 0 2 (by decide)]
  have h20 : S 2 0 = T 2 0 - x * T 0 0 := by
    simp [S, shear, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_three]
    ring
  have h21 : S 2 1 = T 2 1 + y * T 2 2 := by
    simp [S, shear, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_three,
      hT 0 1 (by decide), hT 0 2 (by decide)]
    ring
  constructor
  · rintro ⟨-, h⟩
    have hs20 := h 2 1 (by decide)
    have hs21 := h 2 0 (by decide)
    change S 2 0 = 0 at hs20
    change S 2 1 = 0 at hs21
    rw [h20] at hs20
    rw [h21] at hs21
    exact ⟨sub_eq_zero.mp hs20, (eq_neg_of_add_eq_zero_left hs21).trans (neg_mul _ _).symm⟩
  · rintro ⟨hX, hY⟩
    refine ⟨ex1_exampleParams_ne hx hy, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact h01
    · change S 2 1 = 0
      rw [h21, hY, neg_mul, neg_add_cancel]
    · change S 2 0 = 0
      rw [h20, hX, sub_self]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

omit [Module ℚ Γ] in
private theorem ex1_example_carries (ν : AddValuation K (WithTop Γ)) (g : LowerPos 3 → K)
    (x y : K) (hx : val0 ν x = val0 ν (g ex1Pos31) - val0 ν (g ex1Pos11))
    (hy : val0 ν y = val0 ν (g ex1Pos32) - val0 ν (g ex1Pos33)) :
    LabelCarriesValues ex1ExampleLabel (fun p => val0 ν (g p))
      (fun i => val0 ν (ex1ExampleParams x y i)) := by
  intro e
  by_cases h31 : e = ex1Pos31
  · subst e
    change val0 ν (g ex1Pos31) - val0 ν (g ex1Pos11) = ∑ j : Fin 2, _
    rw [Fin.sum_univ_two]
    change _ = (1 : ℤ) • val0 ν x + (0 : ℤ) • val0 ν y
    simpa only [one_zsmul, zero_zsmul, add_zero] using hx.symm
  · by_cases h33 : e = ex1Pos33
    · subst e
      change val0 ν (g ex1Pos33) - val0 ν (g ex1Pos32) = ∑ j : Fin 2, _
      rw [Fin.sum_univ_two]
      change _ = (0 : ℤ) • val0 ν x + (-1 : ℤ) • val0 ν y
      rw [zero_zsmul, zero_add, neg_one_zsmul, hy, neg_sub]
    · simp [ex1ExampleLabel, h31, h33]

omit [Module ℚ Γ] in
/-- The solved parameters and their unit rescaling lie in the same prescribed
label fiber. Only the solved parameters satisfy the incidence equations. -/
theorem ex_label_scaled_fiber (ν : AddValuation K (WithTop Γ)) (T : Matrix (Fin 3) (Fin 3) K)
    (hT : IsLowerTri T) (hg : ∀ e : LowerPos 3, T e.row e.col ≠ 0)
    (scale : Kˣ) (hscale : (scale : K) ≠ 1) (hscaleOrder : ν (scale : K) = 0) :
    let x := T 2 0 / T 0 0
    let y := -T 2 1 / T 2 2
    let F := PrescribedLabelFiber ν ex1ExampleLabel (fun e => T e.row e.col)
    ∃ q q' : F, q.val = ex1ExampleParams x y ∧
      q'.val = ex1ExampleParams ((scale : K) * x) y ∧
      ChartSolution ex1A ex1A' ex1Z T q.val ∧ ¬ ChartSolution ex1A ex1A' ex1Z T q'.val := by
  intro x y F
  have h00 : T 0 0 ≠ 0 := hg ex1Pos11
  have h20 : T 2 0 ≠ 0 := hg ex1Pos31
  have h21 : T 2 1 ≠ 0 := hg ex1Pos32
  have h22 : T 2 2 ≠ 0 := hg ex1Pos33
  have hx : x ≠ 0 := div_ne_zero h20 h00
  have hy : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr h21) h22
  have hscaledX : (scale : K) * x ≠ 0 := mul_ne_zero scale.ne_zero hx
  have hxval : val0 ν x = val0 ν (T 2 0) - val0 ν (T 0 0) := val0_div_eq ν h20 h00
  have hyval : val0 ν y = val0 ν (T 2 1) - val0 ν (T 2 2) := by
    change val0 ν (-T 2 1 / T 2 2) = _
    rw [val0_div_eq ν (neg_ne_zero.mpr h21) h22, val0_neg]
  have hscaleValue : val0 ν (scale : K) = 0 := by
    apply WithTop.coe_inj.mp
    rw [coe_val0 ν scale.ne_zero, WithTop.coe_zero, hscaleOrder]
  have hscaledXValue : val0 ν ((scale : K) * x) = val0 ν (T 2 0) - val0 ν (T 0 0) := by
    rw [val0_mul ν scale.ne_zero hx, hscaleValue, zero_add, hxval]
  let q : F := ⟨ex1ExampleParams x y, ex1_exampleParams_ne hx hy,
    ex1_example_carries ν (fun e => T e.row e.col) x y hxval hyval⟩
  let q' : F := ⟨ex1ExampleParams ((scale : K) * x) y, ex1_exampleParams_ne hscaledX hy,
    ex1_example_carries ν (fun e => T e.row e.col) ((scale : K) * x) y hscaledXValue hyval⟩
  have hd (i : Fin 3) : T i i ≠ 0 := hg (LowerPos.mk i i le_rfl)
  have hX : T 2 0 = x * T 0 0 := (div_mul_cancel₀ _ h00).symm
  have hY : T 2 1 = -y * T 2 2 := by
    change T 2 1 = -(-T 2 1 / T 2 2) * T 2 2
    rw [neg_mul, div_mul_cancel₀ _ h22, neg_neg]
  refine ⟨q, q', rfl, rfl, (ex1_chart_solution_iff T hT hd hx hy).mpr ⟨hX, hY⟩, ?_⟩
  intro h
  have hX' := ((ex1_chart_solution_iff T hT hd hscaledX hy).mp h).1
  have he : ((scale : K) * x) * T 0 0 = (1 * x) * T 0 0 := by
    simpa only [one_mul] using hX'.symm.trans hX
  exact hscale (mul_right_cancel₀ hx (mul_right_cancel₀ h00 he))

/-- The example label with the chart's parameter index. -/
abbrev ex1ChartLabel : Label 3 (numParams ex1A ex1A' ex1Z) := ex1ExampleLabel

/-- The chart label of the first example is a label. -/
theorem ex1_chart_isLabel : ex1ChartLabel.IsLabel ex1Z := ex1_example_isLabel

variable {k : Type} [Field k] [Algebra k K]

end Counting
