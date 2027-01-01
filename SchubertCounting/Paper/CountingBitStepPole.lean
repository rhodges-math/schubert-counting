module

public import SchubertCounting.Paper.CountingBitStepUpdate

/-! # The pole example of §8.1

The pencil in one variable of size `a = 1` with `A_0 = 0` and `A_1 = π^t`, with
`η_r = η_c = π^s`. At a tuple `S` with `S_1` invertible (inverse `V`), `A(S) = π^t S_1`,
`A(S)⁻¹ (Id ⊗ η_c)` and `(Id ⊗ η_r) A(S)⁻¹` are `π^{s-t} V`, and `f(S) = π^{2s-t} V`. For
`t = 2j`, `s = j` (the example before (8.8)) `f(S) = V = S_1⁻¹` is integral while the
intermediate matrices have entries of order `-j`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {p : ℕ}

local notation "alg" => algebraMap K (Laur D)

/-- The pencil `A(𝖦) = π^t 𝖦_1` of size one in one variable. -/
def poleA (t : ℤ) : Option (Fin 1) → Matrix (Fin 1) (Fin 1) (Laur D)
  | none => 0
  | some _ => Matrix.of fun _ _ => piPow t

/-- The row or column `π^s` of length one. -/
def poleEta (s : ℤ) : Fin 1 → Laur D := fun _ => piPow s

/-- A matrix over `K` acting on the copies of the coefficient space of size one. -/
def kmap (M : Matrix (Fin p) (Fin p) K) : Matrix (Fin 1 × Fin p) (Fin 1 × Fin p) (Laur D) :=
  (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 1) (Fin 1) K) M).map alg

/-- `kmap` is multiplicative. -/
theorem kmap_mul (M N : Matrix (Fin p) (Fin p) K) :
    (kmap M * kmap N : Matrix (Fin 1 × Fin p) (Fin 1 × Fin p) (Laur D)) = kmap (M * N) := by
  rw [kmap, kmap, kmap, ← Matrix.map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `kmap` preserves the identity. -/
theorem kmap_one : (kmap (1 : Matrix (Fin p) (Fin p) K) : Matrix _ _ (Laur D)) = 1 := by
  rw [kmap, Matrix.one_kronecker_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- `piScale 0` is the identity. -/
theorem piScale_zero_eq {m n : Type*} (X : Matrix m n (Laur D)) : piScale 0 X = X := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.of_apply, piPow_zero, one_mul]

private theorem piScale_mul_piScale {m n l : Type*} [Fintype n] (a b : ℤ)
    (X : Matrix m n (Laur D)) (Y : Matrix n l (Laur D)) :
    piScale a X * piScale b Y = piScale (a + b) (X * Y) := by
  rw [piScale_mulL, mul_piScaleR, piScale_piScale_add]

/-- `A(S) = π^t S_1`. -/
theorem poleA_eval (t : ℤ) (S : Fin 1 → Matrix (Fin p) (Fin p) K) :
    tensMat (poleA (D := D) t) (optLetter S) = piScale t (kmap (S 0)) := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  obtain rfl : x₁ = 0 := Subsingleton.elim _ _
  obtain rfl : y₁ = 0 := Subsingleton.elim _ _
  simp [tensMat, Fintype.sum_option, poleA, optLetter, kmap, piScale,
    Matrix.kroneckerMap_apply]

/-- With `S_1 V = V S_1 = 1`: `A(S)⁻¹ = π^{-t} V`. -/
theorem poleA_inverse (t : ℤ) (S : Fin 1 → Matrix (Fin p) (Fin p) K)
    (V : Matrix (Fin p) (Fin p) K) (h₁ : S 0 * V = 1) (h₂ : V * S 0 = 1) :
    Ring.inverse (tensMat (poleA (D := D) t) (optLetter S)) = piScale (-t) (kmap V) := by
  let u : (Matrix (Fin 1 × Fin p) (Fin 1 × Fin p) (Laur D))ˣ :=
    ⟨piScale t (kmap (S 0)), piScale (-t) (kmap V), by
      rw [piScale_mul_piScale, kmap_mul, h₁, kmap_one, add_neg_cancel, piScale_zero_eq], by
      rw [piScale_mul_piScale, kmap_mul, h₂, kmap_one, neg_add_cancel, piScale_zero_eq]⟩
  rw [poleA_eval]
  exact Ring.inverse_unit u

private theorem repeatRow_pole (s : ℤ) :
    (repeatRow (poleEta (D := D) s) : Matrix (Fin p) (Fin 1 × Fin p) (Laur D)) =
      piScale s (repeatRow fun _ : Fin 1 => (1 : Laur D)) := by
  refine Matrix.ext fun i q => ?_
  simp only [repeatRow, poleEta, piScale, Matrix.of_apply]
  split_ifs <;> simp

private theorem repeatCol_pole (s : ℤ) :
    (repeatCol (poleEta (D := D) s) : Matrix (Fin 1 × Fin p) (Fin p) (Laur D)) =
      piScale s (repeatCol fun _ : Fin 1 => (1 : Laur D)) := by
  refine Matrix.ext fun q i => ?_
  simp only [repeatCol, poleEta, piScale, Matrix.of_apply]
  split_ifs <;> simp

private theorem row_kmap_col (V : Matrix (Fin p) (Fin p) K) :
    ((repeatRow fun _ : Fin 1 => (1 : Laur D)) * kmap V * repeatCol fun _ : Fin 1 => (1 : Laur D) :
      Matrix (Fin p) (Fin p) (Laur D)) = V.map alg := by
  refine Matrix.ext fun i j => ?_
  simp [repeatRow, repeatCol, kmap, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]

/-- `f(S) = π^{2s-t} V`. -/
theorem poleA_output (t s : ℤ) (S : Fin 1 → Matrix (Fin p) (Fin p) K)
    (V : Matrix (Fin p) (Fin p) K) (h₁ : S 0 * V = 1) (h₂ : V * S 0 = 1) :
    tupOut (poleA (D := D) t) S (poleEta s) (poleEta s) = piScale (2 * s - t) (V.map alg) := by
  rw [tupOut, outMat, poleA_inverse t S V h₁ h₂, repeatRow_pole, repeatCol_pole,
    piScale_mul_piScale, piScale_mul_piScale, row_kmap_col]
  congr 1
  ring

/-- Block `(·, c)` of `A(S)⁻¹ (Id ⊗ η_c)`: `π^{s-t} V`. -/
theorem poleA_inv_col (t s : ℤ) (S : Fin 1 → Matrix (Fin p) (Fin p) K)
    (V : Matrix (Fin p) (Fin p) K) (h₁ : S 0 * V = 1) (h₂ : V * S 0 = 1) (c d : Fin p) :
    (Ring.inverse (tensMat (poleA (D := D) t) (optLetter S)) * repeatCol (poleEta s) :
      Matrix (Fin 1 × Fin p) (Fin p) (Laur D)) (0, c) d = piPow (-t + s) * alg (V c d) := by
  rw [poleA_inverse t S V h₁ h₂, repeatCol_pole, piScale_mul_piScale]
  simp [piScale, kmap, repeatCol, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]

/-- Block `(c, ·)` of `(Id ⊗ η_r) A(S)⁻¹`: `π^{s-t} V`. -/
theorem poleA_row_inv (t s : ℤ) (S : Fin 1 → Matrix (Fin p) (Fin p) K)
    (V : Matrix (Fin p) (Fin p) K) (h₁ : S 0 * V = 1) (h₂ : V * S 0 = 1) (c d : Fin p) :
    (repeatRow (poleEta s) * Ring.inverse (tensMat (poleA (D := D) t) (optLetter S)) :
      Matrix (Fin p) (Fin 1 × Fin p) (Laur D)) c (0, d) = piPow (s + -t) * alg (V c d) := by
  rw [poleA_inverse t S V h₁ h₂, repeatRow_pole, piScale_mul_piScale]
  simp [piScale, kmap, repeatRow, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]

/-- The order of `π^t` times a nonzero constant is `t`. -/
theorem ordL_piPow_alg (t : ℤ) {v : K} (hv : v ≠ 0) : ordL (piPow t * alg v) = t := by
  have hc : coeffL (piPow t * alg v) t ≠ 0 := by
    rw [coeffL_piPow_mul, sub_self]
    change coeffL (MNSeries.C (algebraMap K D v)) 0 ≠ 0
    rw [coeffL_C, ite_eq_left rfl]
    exact (map_ne_zero (algebraMap K D)).mpr hv
  have hne : piPow t * alg v ≠ 0 := fun h => hc (by rw [h]; rfl)
  rw [ordL_of_ne hne, WithTop.coe_inj]
  refine ordZ_eq (fun i hi => ?_) hc
  rw [coeffL_piPow_mul]
  change coeffL (MNSeries.C (algebraMap K D v)) (i - t) = 0
  rw [coeffL_C, ite_eq_right (by omega)]

/-- **The pole example** (before (8.8)): for `A(𝖦) = π^{2j} 𝖦_1` and `η_r = η_c = π^j`, at a
tuple `S` with `S_1⁻¹ = V`, `f(S) = V` is integral, while `A(S)⁻¹ (Id ⊗ η_c)` and
`(Id ⊗ η_r) A(S)⁻¹` have entries `π^{-j} V_{cd}`, of order `-j` where `V_{cd} ≠ 0`. -/
theorem pole_example (j : ℤ) (S : Fin 1 → Matrix (Fin p) (Fin p) K)
    (V : Matrix (Fin p) (Fin p) K) (h₁ : S 0 * V = 1) (h₂ : V * S 0 = 1) :
    tupOut (poleA (D := D) (2 * j)) S (poleEta j) (poleEta j) = V.map alg ∧
      (∀ c d, V c d ≠ 0 →
        ordL ((Ring.inverse (tensMat (poleA (D := D) (2 * j)) (optLetter S)) *
          repeatCol (poleEta j) : Matrix (Fin 1 × Fin p) (Fin p) (Laur D)) (0, c) d) = -j ∧
        ordL ((repeatRow (poleEta j) * Ring.inverse (tensMat (poleA (D := D) (2 * j))
          (optLetter S)) : Matrix (Fin p) (Fin 1 × Fin p) (Laur D)) c (0, d)) = -j) := by
  refine ⟨?_, fun c d hv => ⟨?_, ?_⟩⟩
  · rw [poleA_output _ _ S V h₁ h₂, show 2 * j - 2 * j = 0 by ring, piScale_zero_eq]
  · rw [poleA_inv_col _ _ S V h₁ h₂, ordL_piPow_alg _ hv]
    congr 1
    ring
  · rw [poleA_row_inv _ _ S V h₁ h₂, ordL_piPow_alg _ hv]
    congr 1
    ring

end

end Counting.BitStep
