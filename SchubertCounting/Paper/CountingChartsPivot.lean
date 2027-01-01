module

public import SchubertCounting.Paper.CountingChartsSolve

/-!
# Observations at pivots, and adjoining a row (recovery of the chart parameters)

Two matrix facts behind the recovery of the chart parameters.

*Pivots.* Suppose every column `t` of a block of columns `C` has an identity block at a pivot
row `piv t` and vanishes above it, with distinct pivots. Then the square on the pivot rows is
invertible, and in the normalized column of pivot `piv c` only the columns of pivot at least
`piv c` occur, the column `c` itself with coefficient `1` (elimination in increasing pivot
order). Hence a block of the normalized column at a row where the columns of larger pivot
vanish is the block of `C` itself (`solveCols_apply_of_pivots`).

*Adjoining a row.* If a block of columns `A` vanishes in row `ρ` and a further column `U` has an
invertible block in row `ρ`, then solving `[A | U]` with the row `ρ` adjoined to the chosen
rows gives the solve of `A` in the old columns (`solveCols_snocCol`). This is the step "a prefix
solve there is a full prefix solve with the last row adjoined".
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ}

section Snoc

variable {α : Type*}

/-- The block of columns `A` followed by the column `U`. -/
def snocCol {l : ℕ} (A : Matrix (Fin n) (Fin l) α) (U : Fin n → α) :
    Matrix (Fin n) (Fin (l + 1)) α :=
  Matrix.of fun r t => Fin.lastCases (motive := fun _ => α) (U r) (A r) t

/-- The rows `R` followed by the row `ρ`. -/
def snocRow {l : ℕ} (R : Fin l → Fin n) (ρ : Fin n) : Fin (l + 1) → Fin n :=
  Fin.lastCases (motive := fun _ => Fin n) ρ R

/-- The old columns of `[A | U]`. -/
@[simp] theorem snocCol_castSucc {l : ℕ} (A : Matrix (Fin n) (Fin l) α) (U : Fin n → α)
    (r : Fin n) (t : Fin l) : snocCol A U r t.castSucc = A r t := by
  simp [snocCol]

/-- The new column of `[A | U]`. -/
@[simp] theorem snocCol_last {l : ℕ} (A : Matrix (Fin n) (Fin l) α) (U : Fin n → α) (r : Fin n) :
    snocCol A U r (Fin.last l) = U r := by
  simp [snocCol]

/-- The old rows of `R, ρ`. -/
@[simp] theorem snocRow_castSucc {l : ℕ} (R : Fin l → Fin n) (ρ : Fin n) (t : Fin l) :
    snocRow R ρ t.castSucc = R t := by
  simp [snocRow]

/-- The new row of `R, ρ`. -/
@[simp] theorem snocRow_last {l : ℕ} (R : Fin l → Fin n) (ρ : Fin n) :
    snocRow R ρ (Fin.last l) = ρ := by
  simp [snocRow]

end Snoc

variable {Q : Type*} [Ring Q]

/-- Column `t` of `C` has the block `1` in row `piv t` and vanishes above it. -/
def HasPivots {l : ℕ} (C : Matrix (Fin n) (Fin l) Q) (piv : Fin l → Fin n) : Prop :=
  (∀ t, C (piv t) t = 1) ∧ ∀ r t, r < piv t → C r t = 0

/-- With distinct pivots, the square on the pivot rows is invertible. -/
theorem isUnit_square_of_hasPivots {l : ℕ} {C : Matrix (Fin n) (Fin l) Q} {piv : Fin l → Fin n}
    (hC : HasPivots C piv) (hinj : Function.Injective piv) : IsUnit (C.submatrix piv id) :=
  isUnit_of_unitriangular (fun t => (piv t).val) n (fun t => (piv t).isLt)
    (fun _ _ h => hinj (Fin.ext h)) _ (fun _ _ h => hC.2 _ _ h) (fun x => hC.1 x)

/-- In the inverse of the pivot square, the column of `c` vanishes at the columns of smaller
pivot and has `1` at `c`. -/
theorem inverse_square_of_hasPivots {l : ℕ} {C : Matrix (Fin n) (Fin l) Q} {piv : Fin l → Fin n}
    (hC : HasPivots C piv) (hinj : Function.Injective piv) (c : Fin l) :
    (∀ t, piv t < piv c → Ring.inverse (C.submatrix piv id) t c = 0) ∧
      Ring.inverse (C.submatrix piv id) c c = 1 := by
  set Si := Ring.inverse (C.submatrix piv id)
  have h1 : C.submatrix piv id * Si = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_square_of_hasPivots hC hinj)
  have hrow : ∀ t, (∀ u, piv u < piv t → Si u c = 0) →
      Si t c = (1 : Matrix (Fin l) (Fin l) Q) t c := by
    intro t ih
    rw [← h1, Matrix.mul_apply, Finset.sum_eq_single t]
    · simp only [Matrix.submatrix_apply, id]
      rw [hC.1 t, one_mul]
    · intro u _ hut
      rcases lt_trichotomy (piv u) (piv t) with h | h | h
      · rw [ih u h, mul_zero]
      · exact absurd (hinj h) hut
      · rw [Matrix.submatrix_apply, id, hC.2 _ _ h, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ t) h
  have hlow : ∀ k, ∀ t, (piv t).val = k → piv t < piv c → Si t c = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht htc
      have hne : t ≠ c := fun h => (lt_irrefl _ (h ▸ htc))
      rw [hrow t fun u hu => ih _ (ht ▸ hu) u rfl (hu.trans htc), Matrix.one_apply_ne hne]
  refine ⟨fun t ht => hlow _ t rfl ht, ?_⟩
  rw [hrow c fun u hu => hlow _ u rfl hu, Matrix.one_apply_eq]

/-- **Observation at a pivot.** If the columns of `C` have distinct pivots, and in row `ρ` every
column of pivot larger than `piv c` vanishes, then the block in row `ρ` of the normalized
column of `c` is the block `C ρ c`. -/
theorem solveCols_apply_of_pivots {l : ℕ} {C : Matrix (Fin n) (Fin l) Q} {piv : Fin l → Fin n}
    (hC : HasPivots C piv) (hinj : Function.Injective piv) (ρ : Fin n) (c : Fin l)
    (hρ : ∀ t, piv c < piv t → C ρ t = 0) : solveCols C piv ρ c = C ρ c := by
  obtain ⟨hlow, hcc⟩ := inverse_square_of_hasPivots hC hinj c
  rw [solveCols, Matrix.mul_apply, Finset.sum_eq_single c]
  · rw [hcc, mul_one]
  · intro u _ huc
    rcases lt_trichotomy (piv u) (piv c) with h | h | h
    · rw [hlow u h, mul_zero]
    · exact absurd (hinj h) huc
    · rw [hρ u h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The inverse of the square of `[A | U]` on the rows `R, ρ`, in terms of the inverse `Ai` of
the square of `A` and an inverse `ui` of the block `U ρ`. -/
def snocInv {l : ℕ} (Ai : Matrix (Fin l) (Fin l) Q) (w : Fin l → Q) (ui : Q) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) Q :=
  Matrix.of fun a b => Fin.lastCases (motive := fun _ => Q)
    (Fin.lastCases (motive := fun _ => Q) ui (fun a' => -(w a') * ui) a)
    (fun b' => Fin.lastCases (motive := fun _ => Q) 0 (fun a' => Ai a' b') a) b

/-- The old block of `snocInv`. -/
@[simp] theorem snocInv_cc {l : ℕ} (Ai : Matrix (Fin l) (Fin l) Q) (w : Fin l → Q) (ui : Q)
    (a b : Fin l) : snocInv Ai w ui a.castSucc b.castSucc = Ai a b := by
  simp [snocInv]

/-- The new column of `snocInv` in the old rows. -/
@[simp] theorem snocInv_cl {l : ℕ} (Ai : Matrix (Fin l) (Fin l) Q) (w : Fin l → Q) (ui : Q)
    (a : Fin l) : snocInv Ai w ui a.castSucc (Fin.last l) = -(w a) * ui := by
  simp [snocInv]

/-- The new row of `snocInv` in the old columns. -/
@[simp] theorem snocInv_lc {l : ℕ} (Ai : Matrix (Fin l) (Fin l) Q) (w : Fin l → Q) (ui : Q)
    (b : Fin l) : snocInv Ai w ui (Fin.last l) b.castSucc = 0 := by
  simp [snocInv]

/-- The corner of `snocInv`. -/
@[simp] theorem snocInv_ll {l : ℕ} (Ai : Matrix (Fin l) (Fin l) Q) (w : Fin l → Q) (ui : Q) :
    snocInv Ai w ui (Fin.last l) (Fin.last l) = ui := by
  simp [snocInv]

/-- **Adjoining a row.** If `A` vanishes in row `ρ`, the block `U ρ` is invertible and the
square of `A` on `R` is invertible, then the square of `[A | U]` on `R, ρ` is invertible, and
the solve of `[A | U]` agrees with the solve of `A` in the columns of `A`. -/
theorem solveCols_snocCol {l : ℕ} (A : Matrix (Fin n) (Fin l) Q) (U : Fin n → Q)
    (R : Fin l → Fin n) (ρ : Fin n) (hA : ∀ t, A ρ t = 0) (hU : IsUnit (U ρ))
    (hR : IsUnit (A.submatrix R id)) :
    IsUnit ((snocCol A U).submatrix (snocRow R ρ) id) ∧
      ∀ r c, solveCols (snocCol A U) (snocRow R ρ) r c.castSucc = solveCols A R r c := by
  set Ai := Ring.inverse (A.submatrix R id)
  set v : Fin l → Q := fun k => U (R k)
  set w := Ai *ᵥ v
  set ui : Q := ↑hU.unit⁻¹
  have hu1 : U ρ * ui = 1 := hU.mul_val_inv
  have hu2 : ui * U ρ = 1 := hU.val_inv_mul
  have e1 : ∀ a b, ∑ k, A (R a) k * Ai k b = (1 : Matrix (Fin l) (Fin l) Q) a b := by
    intro a b
    rw [← Ring.mul_inverse_cancel _ hR]
    rfl
  have e2 : ∀ a b, ∑ k, Ai a k * A (R k) b = (1 : Matrix (Fin l) (Fin l) Q) a b := by
    intro a b
    rw [← Ring.inverse_mul_cancel _ hR]
    rfl
  have hw : ∀ a, ∑ k, A (R a) k * w k = U (R a) := by
    intro a
    have := congrFun (Matrix.mulVec_mulVec v (A.submatrix R id) Ai) a
    rw [Ring.mul_inverse_cancel _ hR, Matrix.one_mulVec] at this
    exact this
  have hw' : ∀ a, ∑ k, Ai a k * U (R k) = w a := fun a => rfl
  set S := (snocCol A U).submatrix (snocRow R ρ) id
  set T := snocInv Ai w ui
  have hST : S * T = 1 := by
    ext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [S, T, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.submatrix_apply, id,
        snocRow_castSucc, snocRow_last, snocCol_castSucc, snocCol_last, snocInv_cc, snocInv_cl,
        snocInv_lc, snocInv_ll, hA, zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    · rw [hu1, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne (Fin.castSucc_lt_last _).ne']
    · simp only [mul_neg, ← mul_assoc, Finset.sum_neg_distrib, ← Finset.sum_mul, hw]
      rw [neg_mul, neg_add_cancel, Matrix.one_apply_ne (Fin.castSucc_lt_last _).ne]
    · rw [e1]
      simp only [Matrix.one_apply, Fin.castSucc_inj]
  have hTS : T * S = 1 := by
    ext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [S, T, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.submatrix_apply, id,
        snocRow_castSucc, snocRow_last, snocCol_castSucc, snocCol_last, snocInv_cc, snocInv_cl,
        snocInv_lc, snocInv_ll, hA, zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
    · rw [hu2, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne (Fin.castSucc_lt_last _).ne']
    · rw [hw', neg_mul, neg_mul, mul_assoc, hu2, mul_one, add_neg_cancel,
        Matrix.one_apply_ne (Fin.castSucc_lt_last _).ne]
    · rw [e2]
      simp only [Matrix.one_apply, Fin.castSucc_inj]
  refine ⟨⟨⟨S, T, hST, hTS⟩, rfl⟩, fun r c => ?_⟩
  rw [solveCols, ring_inverse_eq hST hTS, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [T, snocCol_castSucc, snocCol_last, snocInv_cc, snocInv_lc, mul_zero, add_zero]
  rfl

end Counting
