module

public import SchubertCounting.Paper.CountingShearsChart
public import SchubertCounting.Paper.CountingWeights
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Examples 2.45 and 5.1

Positions are zero-based here: the paper's position `ij` is `(i - 1, j - 1)`, its `E_{ij}` is
`single (i - 1) (j - 1)`, and a permutation in one-line notation `231` is `![1, 2, 0]`.
* First example (Example 2.45), `𝐰 = (213, 132; 231)`: `w₀u = 231`, `w₀v = 312`, `w₀w = 213`; the
  scans give `X = I + xE_{31}` and `Y = I + yE_{32}` (`shearX_ex1b` for `Y`), and
  `𝓔 = diag(1, -1)` has weight one (`ex1_weight`).
* Second example (Example 5.1), `𝐰 = (3142, 2134; 4132)`: `X = I + xE_{21}` and
  `Y = (I + y_1E_{21})(I + y_2E_{32})(I + y_3E_{21})` (`shearX_ex2a`, `shearX_ex2b`); the minor
  on rows `41, 42` and columns `S_{42}, S_{43}` is `y_2 y_3` (`ex2_minor`), where the two terms
  `y_1 y_2` cancel; the four solved equations (`ex2_equations`); and
  `ν y_3 - ν y_1 = ω_{42} - ω_{43} - ω_{32} + ω_{33} > 0` by (2.46) (`ex2_monge`).
-/

@[expose] public section

namespace Counting

open Matrix

/-- `u = 213` in the first example. -/
def ex1U : Equiv.Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

/-- `v = 132` in the first example. -/
def ex1V : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

/-- `w = 231` in the first example. -/
def ex1W : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- `w₀u = 231` in the first example. -/
def ex1A : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- `w₀v = 312` in the first example. -/
def ex1A' : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

/-- `w₀w = 213` in the first example. -/
def ex1Z : Equiv.Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

/-- `u = 3142` in the second example. -/
def ex2U : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

/-- `v = 2134` in the second example. -/
def ex2V : Equiv.Perm (Fin 4) := ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩

/-- `w = 4132` in the second example. -/
def ex2W : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩

/-- `w₀u = 2413` in the second example. -/
def ex2A : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

/-- `w₀v = 3421` in the second example. -/
def ex2A' : Equiv.Perm (Fin 4) := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩

/-- `w₀w = 1423` in the second example. -/
def ex2Z : Equiv.Perm (Fin 4) := ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

variable {K : Type*} [Field K]

/-- **The scan of the first example for `Y`**: the insertion word of `312` is `s_2 s_1`, the
backwards scan from `213` selects `s_1`, and `Y = I + yE_{32}`. -/
theorem shearX_ex1b (q : ℕ → K) : shearX ex1A' ex1Z q = shear 2 1 (q 0) := by
  have hw : insertionWord ex1A' = [⟨1, by decide⟩, ⟨0, by decide⟩] := by decide
  have hs : scanChoices ex1A' ex1Z = [false, true] := by decide
  rw [shearX, hw, hs]
  simp only [shearList, mul_one]
  congr 1

/-- **The scan of the second example for `X`**: the insertion word of `2413` is `s_1 s_3 s_2`,
the backwards scan from `1423` selects `s_2, s_3`, and `X = I + xE_{21}`. -/
theorem shearX_ex2a (q : ℕ → K) : shearX ex2A ex2Z q = shear 1 0 (q 0) := by
  have hw : insertionWord ex2A = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩] := by decide
  have hs : scanChoices ex2A ex2Z = [false, true, true] := by decide
  rw [shearX, hw, hs]
  simp only [shearList, mul_one]
  congr 1

/-- **The scan of the second example for `Y`**: the insertion word of `3421` is
`s_1 s_2 s_1 s_3 s_2`, the backwards scan from `1423` selects `s_2, s_3`, and
`Y = (I + y_1E_{21})(I + y_2E_{32})(I + y_3E_{21})`. -/
theorem shearX_ex2b (q : ℕ → K) :
    shearX ex2A' ex2Z q = shear 1 0 (q 0) * shear 2 1 (q 1) * shear 1 0 (q 2) := by
  have hw : insertionWord ex2A' = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩,
      ⟨2, by decide⟩, ⟨1, by decide⟩] := by decide
  have hs : scanChoices ex2A' ex2Z = [false, false, false, true, true] := by decide
  rw [shearX, hw, hs]
  simp only [shearList, mul_one, zero_add, Nat.reduceAdd, mul_assoc]
  rfl

/-- **The weight of the label of the first example**: `𝓔 = diag(1, -1)`, `|det 𝓔| = 1`. -/
theorem ex1_weight : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).det.natAbs = 1 := by
  simp [Matrix.det_fin_two]

/-- **The minor of the second example**: on rows `41, 42` and columns `S_{42}, S_{43}` the
determinant is `(y_1 + y_3) y_2 - y_1 y_2 = y_2 y_3`; the two terms `y_1 y_2` cancel. -/
theorem ex2_minor (y₁ y₂ y₃ : K) :
    (!![-(y₁ + y₃), y₁ * y₂; 1, -y₂] : Matrix (Fin 2) (Fin 2) K).det = y₂ * y₃ ∧
      (y₁ + y₃) * y₂ - y₁ * y₂ = y₂ * y₃ := by
  refine ⟨?_, by ring⟩
  rw [Matrix.det_fin_two_of]
  ring

/-- **The solved equations of the second example**: for `S` in the space (2.10) (entries at
`11, 22, 33, 42, 43, 44`) and `g = X S Y⁻¹`, `g_{21} = x g_{11} - (y_1 + y_3) g_{22}`,
`g_{32} = -g_{31} / y_1`, `g_{43} = -(g_{41} + (y_1 + y_3) g_{42}) / (y_2 y_3)` and
`g_{33} = g_{31} / (y_1 y_2)`. -/
theorem ex2_equations {x y₁ y₂ y₃ : K} (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) (h₃ : y₃ ≠ 0)
    (s₁₁ s₂₂ s₃₃ s₄₂ s₄₃ s₄₄ : K) :
    let g := shear 1 0 x * !![s₁₁, 0, 0, 0; 0, s₂₂, 0, 0; 0, 0, s₃₃, 0; 0, s₄₂, s₄₃, s₄₄] *
      (shear 1 0 (-y₃) * shear 2 1 (-y₂) * shear 1 0 (-y₁))
    g 1 0 = x * g 0 0 - (y₁ + y₃) * g 1 1 ∧ g 2 1 = -g 2 0 / y₁ ∧
      g 3 2 = -(g 3 0 + (y₁ + y₃) * g 3 1) / (y₂ * y₃) ∧ g 2 2 = g 2 0 / (y₁ * y₂) := by
  intro g
  simp only [g, shear, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.single_apply, Matrix.one_apply]
  simp
  refine ⟨by ring, ?_, ?_, ?_⟩
  all_goals field_simp
  ring

/-- **The inequality of the second example** from (2.46):
`ω_{32} + ω_{43} < ω_{33} + ω_{42}`, i.e.
`ν y_3 - ν y_1 = ω_{42} - ω_{43} - ω_{32} + ω_{33} > 0`. -/
theorem ex2_monge {b : ℕ} {ω : LowerPos 4 → Fin b → ℚ} (hω : IsStrictMonge ω) :
    toLex (ω (LowerPos.mk 2 1 (by decide)) + ω (LowerPos.mk 3 2 (by decide))) <
      toLex (ω (LowerPos.mk 2 2 le_rfl) + ω (LowerPos.mk 3 1 (by decide))) :=
  hω 2 1 3 2 (by decide) le_rfl (by decide)

end Counting
