module

public import SchubertCounting.Paper.CountingMinorCancellationAnchors
public import SchubertCounting.Paper.CountingIncidenceRowCoordinates

/-! # The anchor determinant and the coefficients of the equation for `g_43` (Example 5.1)

The anchor rows `11, 22, 31, 41, 42, 44` of `Inc(q)` are matched in order with its columns
`11, 22, 33, 42, 43, 44` (`ex2_anchorRows_apply`).

* `ex2_anchorDet`: `Δ(q) = det Inc_𝒜(q) = y_1y_2 det(…) = y_1y_2((y_1+y_3)y_2 - y_1y_2) =
  y_1y_2²y_3`.
* `ex2_coeff_43`: in the equation for `g_43`, the coefficient of `g_41` is
  `Δ_{43,41}/Δ = -1/(y_2y_3)` and that of `g_42` is `Δ_{43,42}/Δ = -(y_1+y_3)/(y_2y_3)`, with
  `Δ_{43,41} = -y_1y_2` and `Δ_{43,42} = -y_1y_2(y_1+y_3)`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {K : Type*} [Field K]

/-- The allowed positions `11, 22, 33, 42, 43, 44` of the second example, in increasing
order. -/
def ex2Cols : Fin 6 → AllowedPos ex2Z :=
  ![ex2Col11, ex2Col22, ex2Col33, ex2Col42, ex2Col43, ex2Col44]

/-- The anchors `11, 22, 31, 41, 42, 44` of the second example label, in increasing order. -/
def ex2Anchors : Fin 6 → ex2ExampleLabel.Anchor :=
  ![⟨ex2Pos11, by decide⟩, ⟨ex2Pos22, by decide⟩, ⟨ex2Pos31, by decide⟩,
    ⟨ex2Pos41, by decide⟩, ⟨ex2Pos42, by decide⟩, ⟨ex2Pos44, by decide⟩]

private theorem ex2Cols_mono : StrictMono ex2Cols := by
  show ∀ i j : Fin 6, i < j → ex2Cols i < ex2Cols j
  decide

private theorem ex2Cols_surj : Function.Surjective ex2Cols := by
  show ∀ f : AllowedPos ex2Z, ∃ i, ex2Cols i = f
  decide

private theorem ex2Anchors_mono : StrictMono ex2Anchors := by
  show ∀ i j : Fin 6, i < j → ex2Anchors i < ex2Anchors j
  decide

private theorem ex2Anchors_surj : Function.Surjective ex2Anchors := by
  show ∀ f : ex2ExampleLabel.Anchor, ∃ i, ex2Anchors i = f
  decide

private noncomputable abbrev ex2ColIso : Fin 6 ≃o AllowedPos ex2Z :=
  StrictMono.orderIsoOfSurjective ex2Cols ex2Cols_mono ex2Cols_surj

/-- The anchors `11, 22, 31, 41, 42, 44` are matched in order with the columns
`11, 22, 33, 42, 43, 44` of `Inc(q)`. -/
theorem ex2_anchorRows_apply (i : Fin 6) :
    anchorRows ex2Z ex2ExampleLabel (ex2Cols i) = (ex2Anchors i).1 := by
  have hc := ex2_example_isLabel.card_anchor
  let o₂ := StrictMono.orderIsoOfSurjective ex2Anchors ex2Anchors_mono ex2Anchors_surj
  have h : (Fintype.orderIsoFinOfCardEq (AllowedPos ex2Z) rfl).symm.trans
      (Fintype.orderIsoFinOfCardEq ex2ExampleLabel.Anchor hc) = ex2ColIso.symm.trans o₂ :=
    Subsingleton.elim _ _
  have h₁ : ex2ColIso.symm (ex2Cols i) = i :=
    ex2ColIso.symm_apply_eq.mpr (congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) i).symm
  simp only [anchorRows, hc, ↓reduceDIte]
  change (((Fintype.orderIsoFinOfCardEq (AllowedPos ex2Z) rfl).symm.trans
      (Fintype.orderIsoFinOfCardEq ex2ExampleLabel.Anchor hc)) (ex2Cols i)).1 = _
  rw [h, OrderIso.trans_apply, h₁, StrictMono.coe_orderIsoOfSurjective]

/-- `J(S_42) = 41` and `J(S_43) = 42`. -/
theorem ex2_anchorRows_42_43 :
    anchorRows ex2Z ex2ExampleLabel ex2Col42 = ex2Pos41 ∧
      anchorRows ex2Z ex2ExampleLabel ex2Col43 = ex2Pos42 :=
  ⟨ex2_anchorRows_apply 3, ex2_anchorRows_apply 4⟩

private theorem ex2_anchorSquare (x y₁ y₂ y₃ : K) :
    ((paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]).submatrix
        (anchorRows ex2Z ex2ExampleLabel) id).submatrix ex2ColIso ex2ColIso =
      !![1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, y₁ * y₂, 0, 0, 0;
        0, 0, 0, -(y₁ + y₃), y₁ * y₂, 0; 0, 0, 0, 1, -y₂, 0; 0, 0, 0, 0, 0, 1] := by
  have hent (i j : Fin 6) :
      ((paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]).submatrix
        (anchorRows ex2Z ex2ExampleLabel) id).submatrix ex2ColIso ex2ColIso i j =
      spaceMap (z := ex2Z) (shear 1 0 x)
        !![1, 0, 0, 0; -(y₁ + y₃), 1, 0, 0; y₁ * y₂, -y₂, 1, 0; 0, 0, 0, 1]
        (ex2Anchors i).1 (ex2Cols j) := by
    rw [submatrix_apply, submatrix_apply, id, StrictMono.coe_orderIsoOfSurjective,
      ex2_anchorRows_apply, ex2_paramMatrix, ex2_LGInv_eq]
  ext i j
  rw [hent]
  fin_cases i <;> fin_cases j <;>
    simp [spaceMap, ex2Anchors, ex2Cols, shear]

/-- **The anchor determinant of Example 5.1.**
`Δ(q) = det Inc_𝒜(q) = y_1y_2 det(…) = y_1y_2((y_1+y_3)y_2 - y_1y_2) = y_1y_2²y_3`, where
`det(…)` is the `2 × 2` minor on rows `41, 42` and columns `42, 43`. -/
theorem ex2_anchorDet (x y₁ y₂ y₃ : K) :
    let B := (paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]).submatrix
      (anchorRows ex2Z ex2ExampleLabel) id
    B.det = y₁ * y₂ * (ex2CancelledMinor x y₁ y₂ y₃).det ∧
      B.det = y₁ * y₂ * ((y₁ + y₃) * y₂ - y₁ * y₂) ∧ B.det = y₁ * y₂ ^ 2 * y₃ := by
  intro B
  have hB : B.det = y₁ * y₂ ^ 2 * y₃ := by
    rw [← det_submatrix_equiv_self ex2ColIso.toEquiv B]
    change (B.submatrix ex2ColIso ex2ColIso).det = _
    rw [ex2_anchorSquare]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    ring
  rw [(ex2CancelledMinor_det x y₁ y₂ y₃).2, hB]
  exact ⟨by ring, by ring, rfl⟩

private theorem ex2_graph_column (x y₁ y₂ y₃ : K) (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0)
    (f : AllowedPos ex2Z) :
    let M := paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]
    let J := anchorRows ex2Z ex2ExampleLabel
    let B := M.submatrix J id
    (M * B⁻¹) ex2Pos43 f =
      ex2AnchoredOutput (Pi.single (J f) 1) x y₁ y₂ y₃ ex2Pos43 := by
  intro M J B
  have hJ : Function.Injective J := anchorRows_injective ex2_example_isLabel.card_anchor
  have hg : (Pi.single (J f) (1 : K)) ∘ J = Pi.single f 1 := by
    funext f'
    simp only [Function.comp_apply, Pi.single_apply, hJ.eq_iff]
  have h := congrFun (ex2_anchorGraph_eq (Pi.single (J f) (1 : K)) x y₁ y₂ y₃ h₁ h₂ h₃).2 ex2Pos43
  rw [hg, mulVec_single_one] at h
  exact h

/-- **The coefficients of the equation for `g_43` (Example 5.1).** By Lemma 2.29 the
coefficient of `g_a` is `Δ_{43,a}/Δ`, where `Δ_{43,a}` replaces row `a` of `Inc_𝒜(q)` by row
`43` of `Inc(q)`: for `a = 41` it is `-1/(y_2y_3)` with `Δ_{43,41} = -y_1y_2`, and for `a = 42`
it is `-(y_1+y_3)/(y_2y_3)` with `Δ_{43,42} = -y_1y_2(y_1+y_3)`. -/
theorem ex2_coeff_43 {x y₁ y₂ y₃ : K} (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0) :
    let M := paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃]
    let B := M.submatrix (anchorRows ex2Z ex2ExampleLabel) id
    let Δ₁ := (B.updateRow ex2Col42 (M ex2Pos43)).det
    let Δ₂ := (B.updateRow ex2Col43 (M ex2Pos43)).det
    (M * B⁻¹) ex2Pos43 ex2Col42 = Δ₁ / B.det ∧ Δ₁ / B.det = -1 / (y₂ * y₃) ∧
      Δ₁ = -(y₁ * y₂) ∧
      (M * B⁻¹) ex2Pos43 ex2Col43 = Δ₂ / B.det ∧ Δ₂ / B.det = -(y₁ + y₃) / (y₂ * y₃) ∧
      Δ₂ = -(y₁ * y₂ * (y₁ + y₃)) := by
  intro M B Δ₁ Δ₂
  have hB : B.det = y₁ * y₂ ^ 2 * y₃ := (ex2_anchorDet x y₁ y₂ y₃).2.2
  have hB0 : B.det ≠ 0 := by rw [hB]; exact mul_ne_zero (mul_ne_zero h₁ (pow_ne_zero 2 h₂)) h₃
  have hC (f : AllowedPos ex2Z) : (M * B⁻¹) ex2Pos43 f =
      (B.updateRow f (M ex2Pos43)).det / B.det :=
    Incidence.incidence_graphCoeff_eq_div M _ hB0 ex2Pos43 f
  have hout (a : LowerPos 4) : ex2AnchoredOutput (Pi.single a (1 : K)) x y₁ y₂ y₃ ex2Pos43 =
      -((Pi.single a 1 : LowerPos 4 → K) ex2Pos41 +
        (y₁ + y₃) * (Pi.single a 1 : LowerPos 4 → K) ex2Pos42) / (y₂ * y₃) := by
    simp only [ex2AnchoredOutput, show ¬ex2Pos43 = ex2Pos21 by decide,
      show ¬ex2Pos43 = ex2Pos32 by decide, show ¬ex2Pos43 = ex2Pos33 by decide, ↓reduceIte]
  have hc₁ : (M * B⁻¹) ex2Pos43 ex2Col42 = -1 / (y₂ * y₃) := by
    rw [ex2_graph_column x y₁ y₂ y₃ h₁ h₂ h₃, ex2_anchorRows_42_43.1, hout,
      Pi.single_eq_same, Pi.single_eq_of_ne (show ex2Pos42 ≠ ex2Pos41 by decide)]
    ring
  have hc₂ : (M * B⁻¹) ex2Pos43 ex2Col43 = -(y₁ + y₃) / (y₂ * y₃) := by
    rw [ex2_graph_column x y₁ y₂ y₃ h₁ h₂ h₃, ex2_anchorRows_42_43.2, hout,
      Pi.single_eq_same, Pi.single_eq_of_ne (show ex2Pos41 ≠ ex2Pos42 by decide)]
    ring
  have hd₁ : Δ₁ / B.det = -1 / (y₂ * y₃) := (hC ex2Col42).symm.trans hc₁
  have hd₂ : Δ₂ / B.det = -(y₁ + y₃) / (y₂ * y₃) := (hC ex2Col43).symm.trans hc₂
  refine ⟨hC ex2Col42, hd₁, ?_, hC ex2Col43, hd₂, ?_⟩
  · rw [div_eq_div_iff hB0 (mul_ne_zero h₂ h₃), hB] at hd₁
    apply mul_right_cancel₀ (mul_ne_zero h₂ h₃)
    linear_combination hd₁
  · rw [div_eq_div_iff hB0 (mul_ne_zero h₂ h₃), hB] at hd₂
    apply mul_right_cancel₀ (mul_ne_zero h₂ h₃)
    linear_combination hd₂

end Counting
