module

public import SchubertCounting.Paper.CountingMinorCancellationGraph

/-! # The incidence equation and the anchor determinant in Example 5.1

`𝐰 = (3142, 2134; 4132)`, positions zero-based (`ij` is `(i-1, j-1)`).

* `ex2_allowed_positions`: the support of the stabilizer Lie algebra is `11,22,33,42,43,44`.
* `ex2_chart_matrix`: `L_G L_G⁻¹ = I` for the displayed `L_G⁻¹`, and `g = L_F S L_G⁻¹` is the
  displayed matrix; `ex2_incidence_apply`: the same for the incidence matrix `Inc(q)`.
* `ex2_free_entries`: `S_11 = g_11`, `S_22 = g_22`, `S_33 = g_31/(y_1y_2)`, `S_44 = g_44`, and
  `(g_41, g_42)` is the displayed `2 × 2` matrix applied to `(S_42, S_43)`.
* `ex2_anchorDet`: `Δ(q) = det Inc_𝒜(q) = y_1y_2 det(…) = y_1y_2((y_1+y_3)y_2 - y_1y_2) =
  y_1y_2²y_3`.
* `ex2_coeff_43`: the coefficients of `g_41`, `g_42` in the equation for `g_43` are
  `Δ_{43,41}/Δ = -1/(y_2y_3)` and `Δ_{43,42}/Δ = -(y_1+y_3)/(y_2y_3)`, with
  `Δ_{43,41} = -y_1y_2` and `Δ_{43,42} = -y_1y_2(y_1+y_3)`.
-/

@[expose] public section

namespace Counting

open Matrix

variable {K : Type*} [Field K]

/-- The column `S_11` of the incidence matrix. -/
abbrev ex2Col11 : AllowedPos ex2Z := ⟨ex2Pos11, by decide⟩
/-- The column `S_22` of the incidence matrix. -/
abbrev ex2Col22 : AllowedPos ex2Z := ⟨ex2Pos22, by decide⟩
/-- The column `S_33` of the incidence matrix. -/
abbrev ex2Col33 : AllowedPos ex2Z := ⟨ex2Pos33, by decide⟩
/-- The column `S_42` of the incidence matrix. -/
abbrev ex2Col42 : AllowedPos ex2Z := ⟨ex2Pos42, by decide⟩
/-- The column `S_43` of the incidence matrix. -/
abbrev ex2Col43 : AllowedPos ex2Z := ⟨ex2Pos43, by decide⟩
/-- The column `S_44` of the incidence matrix. -/
abbrev ex2Col44 : AllowedPos ex2Z := ⟨ex2Pos44, by decide⟩

/-- The support of the stabilizer Lie algebra consists of `11, 22, 33, 42, 43, 44`. -/
theorem ex2_allowed_positions (p : LowerPos 4) :
    (∃ f : AllowedPos ex2Z, f.1 = p) ↔ p = ex2Pos11 ∨ p = ex2Pos22 ∨ p = ex2Pos33 ∨
      p = ex2Pos42 ∨ p = ex2Pos43 ∨ p = ex2Pos44 := by
  revert p
  decide

private theorem ex2_allowed_cases (f : AllowedPos ex2Z) :
    f = ex2Col11 ∨ f = ex2Col22 ∨ f = ex2Col33 ∨ f = ex2Col42 ∨ f = ex2Col43 ∨ f = ex2Col44 := by
  revert f
  decide

/-- The inverse `L_G⁻¹ = (I - y_3E_{21})(I - y_2E_{32})(I - y_1E_{21})`. -/
abbrev ex2LGInv (y₁ y₂ y₃ : K) : Matrix (Fin 4) (Fin 4) K :=
  shear 1 0 (-y₃) * shear 2 1 (-y₂) * shear 1 0 (-y₁)

private theorem ex2_shearXInv (q : ℕ → K) :
    shearXInv ex2A' ex2Z q = ex2LGInv (q 0) (q 1) (q 2) := by
  have hw : insertionWord ex2A' = [(0 : Fin 3), 1, 0, 2, 1] := by decide
  have hs : scanChoices ex2A' ex2Z = [false, false, false, true, true] := by decide
  rw [shearXInv, hw, hs]
  simp only [shearListInv, one_mul, zero_add, Nat.reduceAdd]
  rfl

/-- The displayed solution `g` of the incidence equation in terms of the free entries of `S`. -/
def ex2ChartG (x y₁ y₂ y₃ s₁₁ s₂₂ s₃₃ s₄₂ s₄₃ s₄₄ : K) : Matrix (Fin 4) (Fin 4) K :=
  !![s₁₁, 0, 0, 0;
    x * s₁₁ - (y₁ + y₃) * s₂₂, s₂₂, 0, 0;
    y₁ * y₂ * s₃₃, -y₂ * s₃₃, s₃₃, 0;
    -(y₁ + y₃) * s₄₂ + y₁ * y₂ * s₄₃, s₄₂ - y₂ * s₄₃, s₄₃, s₄₄]

/-- The product `L_F S` for `L_F = I + xE_{21}` (`shearX_ex2a`). -/
private theorem ex2_LF_mul (x s₁₁ s₂₂ s₃₃ s₄₂ s₄₃ s₄₄ : K) :
    shear 1 0 x * !![s₁₁, 0, 0, 0; 0, s₂₂, 0, 0; 0, 0, s₃₃, 0; 0, s₄₂, s₄₃, s₄₄] =
      !![s₁₁, 0, 0, 0; x * s₁₁, s₂₂, 0, 0; 0, 0, s₃₃, 0; 0, s₄₂, s₄₃, s₄₄] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply]

/-- The displayed inverse `L_G⁻¹ = I - (y_1+y_3)E_{21} - y_2E_{32} + y_1y_2E_{31}`. -/
theorem ex2_LGInv_eq (y₁ y₂ y₃ : K) :
    ex2LGInv y₁ y₂ y₃ = !![1, 0, 0, 0; -(y₁ + y₃), 1, 0, 0; y₁ * y₂, -y₂, 1, 0; 0, 0, 0, 1] := by
  have h₁ : shear 2 1 (-y₂) * shear 1 0 (-y₁) =
      (!![1, 0, 0, 0; -y₁, 1, 0, 0; y₁ * y₂, -y₂, 1, 0; 0, 0, 0, 1] :
        Matrix (Fin 4) (Fin 4) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shear, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply, Matrix.one_apply,
        mul_comm]
  rw [ex2LGInv, mul_assoc, h₁]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply]

/-- `L_G = (I + y_1E_{21})(I + y_2E_{32})(I + y_3E_{21})` (`shearX_ex2b`) has the displayed
inverse `L_G⁻¹`, and the incidence equation `g = L_F S L_G⁻¹` with `L_F = I + xE_{21}`
(`shearX_ex2a`) gives the displayed `g`. -/
theorem ex2_chart_matrix (x y₁ y₂ y₃ s₁₁ s₂₂ s₃₃ s₄₂ s₄₃ s₄₄ : K) :
    shear 1 0 y₁ * shear 2 1 y₂ * shear 1 0 y₃ * ex2LGInv y₁ y₂ y₃ = 1 ∧
      shear 1 0 x * !![s₁₁, 0, 0, 0; 0, s₂₂, 0, 0; 0, 0, s₃₃, 0; 0, s₄₂, s₄₃, s₄₄] *
        ex2LGInv y₁ y₂ y₃ = ex2ChartG x y₁ y₂ y₃ s₁₁ s₂₂ s₃₃ s₄₂ s₄₃ s₄₄ := by
  refine ⟨?_, ?_⟩
  · let q : ℕ → K := fun j => [y₁, y₂, y₃].getD j 0
    have h := shearX_mul_shearXInv ex2A' ex2Z q
    rw [shearX_ex2b, ex2_shearXInv] at h
    exact h
  · rw [ex2_LF_mul, ex2_LGInv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ex2ChartG, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals ring

/-- The general element `S` of the space of (2.10) with free entries `s`. -/
theorem ex2_spaceElem (s : AllowedPos ex2Z → K) :
    spaceElem s = !![s ex2Col11, 0, 0, 0; 0, s ex2Col22, 0, 0; 0, 0, s ex2Col33, 0;
      0, s ex2Col42, s ex2Col43, s ex2Col44] := by
  let S : Matrix (Fin 4) (Fin 4) K := !![s ex2Col11, 0, 0, 0; 0, s ex2Col22, 0, 0;
    0, 0, s ex2Col33, 0; 0, s ex2Col42, s ex2Col43, s ex2Col44]
  have hS : S = spaceElem (z := ex2Z) (fun f => S f.val.row f.val.col) := by
    apply eq_spaceElem
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, S]
    · intro i j hij
      have hz (k : Fin 4) : ex2Z k = (![0, 3, 1, 2] : Fin 4 → Fin 4) k := rfl
      rw [hz, hz]
      fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, S]
  have hs : (fun f : AllowedPos ex2Z => S f.val.row f.val.col) = s := by
    funext f
    rcases ex2_allowed_cases f with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  calc spaceElem s = spaceElem (z := ex2Z) (fun f => S f.val.row f.val.col) := by rw [hs]
    _ = S := hS.symm

/-- `Inc(q)` is the matrix of `S ↦ L_F S L_G⁻¹`. -/
theorem ex2_paramMatrix (x y₁ y₂ y₃ : K) :
    paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃] =
      spaceMap (z := ex2Z) (shear 1 0 x) (ex2LGInv y₁ y₂ y₃) := by
  unfold paramMatrix
  rw [shearX_ex2a, ex2_shearXInv]
  rfl

/-- The incidence matrix `Inc(q)` applied to the free entries `s` of `S` is the displayed `g`. -/
theorem ex2_incidence_apply (x y₁ y₂ y₃ : K) (s : AllowedPos ex2Z → K) (e : LowerPos 4) :
    (paramMatrix ex2A ex2A' ex2Z ![x, y₁, y₂, y₃] *ᵥ s) e =
      ex2ChartG x y₁ y₂ y₃ (s ex2Col11) (s ex2Col22) (s ex2Col33) (s ex2Col42) (s ex2Col43)
        (s ex2Col44) e.row e.col := by
  rw [ex2_paramMatrix, ← mul_spaceElem_mul_eq, ex2_spaceElem]
  exact congrArg (fun A : Matrix (Fin 4) (Fin 4) K => A e.row e.col)
    (ex2_chart_matrix x y₁ y₂ y₃ _ _ _ _ _ _).2

/-- The free entries of `S` in terms of the anchor entries of `g`: `S_11 = g_11`,
`S_22 = g_22`, `S_33 = g_31/(y_1y_2)`, `S_44 = g_44`, and `(g_41, g_42)` is the displayed
`2 × 2` matrix (the rows `41, 42` and columns `42, 43` of `Inc(q)`) applied to `(S_42, S_43)`. -/
theorem ex2_free_entries {x y₁ y₂ y₃ : K} (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0)
    (s₁₁ s₂₂ s₃₃ s₄₂ s₄₃ s₄₄ : K) :
    let g := ex2ChartG x y₁ y₂ y₃ s₁₁ s₂₂ s₃₃ s₄₂ s₄₃ s₄₄
    s₁₁ = g 0 0 ∧ s₂₂ = g 1 1 ∧ s₃₃ = g 2 0 / (y₁ * y₂) ∧ s₄₄ = g 3 3 ∧
      ![g 3 0, g 3 1] = !![-(y₁ + y₃), y₁ * y₂; 1, -y₂] *ᵥ ![s₄₂, s₄₃] ∧
      ex2CancelledMinor x y₁ y₂ y₃ = !![-(y₁ + y₃), y₁ * y₂; 1, -y₂] := by
  intro g
  refine ⟨rfl, rfl, ?_, rfl, ?_, ex2CancelledMinor_eq x y₁ y₂ y₃⟩
  · change s₃₃ = y₁ * y₂ * s₃₃ / (y₁ * y₂)
    rw [mul_div_cancel_left₀ _ (mul_ne_zero h₁ h₂)]
  · ext i
    fin_cases i <;> simp [g, ex2ChartG, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

end Counting
