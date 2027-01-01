module

public import SchubertCounting.Paper.CountingBitStepRows

/-! # Lemma 8.19: integral right combinations of columns, with a basis of columns

Over `𝔅(π) = D((π))` for a division ring `D`:

* `integral_columns`: `R x = z` has an integral solution exactly when the order test (8.20)
  holds; and then there is a set `J` of columns of `R` forming a basis of the right column space
  (`R x = 0` with `x` supported on `J` forces `x = 0`, and every column is a right combination
  of the columns in `J`) with `z = ∑_{j ∈ J} R_j x_j` for integral `x_j`.
* `integral_rows`: the analogous assertions for left combinations `y C = z` of the rows of `C`.

The set `J` is the set of pivot columns of the row reduction in the proof
(`integral_columns_pivots`), with the invertible pivot submatrix `R_{I,J}`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields

variable {D : Type*} [DivisionRing D] {a n : ℕ}

private theorem mulVec_supported {r : ℕ} (R : Matrix (Fin a) (Fin n) (Laur D)) (I : Fin r → Fin a)
    (J : Fin r → Fin n) (hJ : Function.Injective J) (x : Fin n → Laur D)
    (hx : ∀ j ∉ Set.range J, x j = 0) (k : Fin r) :
    (R *ᵥ x) (I k) = (R.submatrix I J *ᵥ fun k => x (J k)) k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Fintype.sum_of_injective J hJ _ _ (fun j hj => by rw [hx j hj, mul_zero])
    (fun _ => rfl)).symm

/-- **Lemma 8.19**, basis of columns: if the order test (8.20) holds for `R` and `z`, some set
`J` of columns of `R` is a basis of the right column space of `R` over `𝔅(π)`, and
`z = ∑_{j ∈ J} R_j x_j` with integral `x_j`. -/
theorem integral_columns_basis (R : Matrix (Fin a) (Fin n) (Laur D)) (z : Fin a → Laur D)
    (hz : ColumnOrderTest R z) :
    ∃ J : Finset (Fin n),
      (∀ x : Fin n → Laur D, (∀ j ∉ J, x j = 0) → R *ᵥ x = 0 → x = 0) ∧
      (∀ j, ∃ x : Fin n → Laur D, (∀ j' ∉ J, x j' = 0) ∧ R *ᵥ x = fun i => R i j) ∧
      ∃ x : Fin n → Laur D, (∀ j ∉ J, x j = 0) ∧ (∀ j, IsIntL (x j)) ∧ R *ᵥ x = z := by
  obtain ⟨I, J, P, hP, hJ, hcl⟩ := integral_columns_pivots R _ rfl
  have hmem : ∀ j, j ∈ Finset.univ.image J ↔ j ∈ Set.range J := fun j => by simp
  let sol : (Fin a → Laur D) → Fin n → Laur D := fun w =>
    Function.extend J ((P⁻¹).val *ᵥ fun k => w (I k)) 0
  have hsolJ : ∀ w k, sol w (J k) = ((P⁻¹).val *ᵥ fun k => w (I k)) k :=
    fun w k => hJ.extend_apply _ _ k
  have hsol0 : ∀ w, ∀ j ∉ Set.range J, sol w j = 0 := fun w j hj => by
    simp only [sol]
    rw [Function.extend_apply' _ _ _ (by simpa using hj)]
    rfl
  refine ⟨Finset.univ.image J, fun x hx hRx => ?_, fun j => ?_, ?_⟩
  · have hx' : ∀ j ∉ Set.range J, x j = 0 := fun j hj => hx j (by rwa [hmem])
    have hPx : P.val *ᵥ (fun k => x (J k)) = 0 := by
      funext k
      rw [hP, ← mulVec_supported R I J hJ x hx' k, hRx]
      rfl
    have hxJ : (fun k => x (J k)) = 0 := by
      rw [← Matrix.one_mulVec (fun k => x (J k)), ← P.inv_mul, ← Matrix.mulVec_mulVec, hPx,
        Matrix.mulVec_zero]
    funext j
    by_cases hj : j ∈ Set.range J
    · obtain ⟨k, rfl⟩ := hj
      exact congrFun hxJ k
    · exact hx' j hj
  · have htest : ColumnOrderTest R fun i => R i j := fun θ =>
      Finset.inf_le (f := fun j => ordL ((θ ᵥ* R) j)) (Finset.mem_univ j)
    refine ⟨sol fun i => R i j, fun j' hj' => hsol0 (fun i => R i j) j' (by rwa [← hmem]), ?_⟩
    exact (hcl _ htest _ (hsolJ (fun i => R i j)) (hsol0 (fun i => R i j))).2
  · refine ⟨sol z, fun j hj => hsol0 z j (by rwa [← hmem]), hcl z hz _ (hsolJ z) (hsol0 z)⟩

/-- **Lemma 8.19.** Let `R ∈ Mat_{a×n}(𝔅(π))` and `z ∈ 𝔅(π)^a`. The equation `R x = z` has an
integral solution exactly when the order test (8.20) holds:
`ord_π(θ z) ≥ min_j ord_π(θ R_j)` for every row `θ`. Moreover, if (8.20) holds, there is a set
`J` of columns of `R` forming a basis of the right column space of `R` over `𝔅(π)` such that
`z = ∑_{j ∈ J} R_j x_j` for some integral `x_j`. -/
theorem integral_columns (R : Matrix (Fin a) (Fin n) (Laur D)) (z : Fin a → Laur D) :
    ((∃ x : Fin n → Laur D, (∀ j, IsIntL (x j)) ∧ R *ᵥ x = z) ↔ ColumnOrderTest R z) ∧
      (ColumnOrderTest R z → ∃ J : Finset (Fin n),
        (∀ x : Fin n → Laur D, (∀ j ∉ J, x j = 0) → R *ᵥ x = 0 → x = 0) ∧
        (∀ j, ∃ x : Fin n → Laur D, (∀ j' ∉ J, x j' = 0) ∧ R *ᵥ x = fun i => R i j) ∧
        ∃ x : Fin n → Laur D, (∀ j ∉ J, x j = 0) ∧ (∀ j, IsIntL (x j)) ∧ R *ᵥ x = z) :=
  ⟨integral_columns_iff R z, integral_columns_basis R z⟩

private theorem vecMul_supported {r : ℕ} (C : Matrix (Fin n) (Fin a) (Laur D)) (I : Fin r → Fin n)
    (J : Fin r → Fin a) (hI : Function.Injective I) (y : Fin n → Laur D)
    (hy : ∀ i ∉ Set.range I, y i = 0) (k : Fin r) :
    (y ᵥ* C) (J k) = ((fun k => y (I k)) ᵥ* C.submatrix I J) k := by
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
  exact (Fintype.sum_of_injective I hI _ _ (fun i hi => by rw [hy i hi, zero_mul])
    (fun _ => rfl)).symm

/-- **Lemma 8.19**, basis of rows: if the row order test holds for `C` and the row `z`, some set
`I` of rows of `C` is a basis of the left row space of `C` over `𝔅(π)`, and
`z = ∑_{i ∈ I} y_i C_i` with integral `y_i`. -/
theorem integral_rows_basis (C : Matrix (Fin n) (Fin a) (Laur D)) (z : Fin a → Laur D)
    (hz : RowOrderTest C z) :
    ∃ I : Finset (Fin n),
      (∀ y : Fin n → Laur D, (∀ i ∉ I, y i = 0) → y ᵥ* C = 0 → y = 0) ∧
      (∀ i, ∃ y : Fin n → Laur D, (∀ i' ∉ I, y i' = 0) ∧ y ᵥ* C = C i) ∧
      ∃ y : Fin n → Laur D, (∀ i ∉ I, y i = 0) ∧ (∀ i, IsIntL (y i)) ∧ y ᵥ* C = z := by
  obtain ⟨I, J, P, hP, hI, hcl⟩ := integral_rows_pivots C _ rfl
  have hmem : ∀ i, i ∈ Finset.univ.image I ↔ i ∈ Set.range I := fun i => by simp
  let sol : (Fin a → Laur D) → Fin n → Laur D := fun w =>
    Function.extend I ((fun k => w (J k)) ᵥ* (P⁻¹).val) 0
  have hsolI : ∀ w k, sol w (I k) = ((fun k => w (J k)) ᵥ* (P⁻¹).val) k :=
    fun w k => hI.extend_apply _ _ k
  have hsol0 : ∀ w, ∀ i ∉ Set.range I, sol w i = 0 := fun w i hi => by
    simp only [sol]
    rw [Function.extend_apply' _ _ _ (by simpa using hi)]
    rfl
  refine ⟨Finset.univ.image I, fun y hy hyC => ?_, fun i => ?_, ?_⟩
  · have hy' : ∀ i ∉ Set.range I, y i = 0 := fun i hi => hy i (by rwa [hmem])
    have hyP : (fun k => y (I k)) ᵥ* P.val = 0 := by
      funext k
      rw [hP, ← vecMul_supported C I J hI y hy' k, hyC]
      rfl
    have hyI : (fun k => y (I k)) = 0 := by
      rw [← Matrix.vecMul_one (fun k => y (I k)), ← P.mul_inv, ← Matrix.vecMul_vecMul, hyP,
        Matrix.zero_vecMul]
    funext i
    by_cases hi : i ∈ Set.range I
    · obtain ⟨k, rfl⟩ := hi
      exact congrFun hyI k
    · exact hy' i hi
  · have htest : RowOrderTest C (C i) := fun θ =>
      Finset.inf_le (f := fun i => ordL ((C *ᵥ θ) i)) (Finset.mem_univ i)
    refine ⟨sol (C i), fun i' hi' => hsol0 (C i) i' (by rwa [← hmem]), ?_⟩
    exact (hcl _ htest _ (hsolI (C i)) (hsol0 (C i))).2
  · refine ⟨sol z, fun i hi => hsol0 z i (by rwa [← hmem]), hcl z hz _ (hsolI z) (hsol0 z)⟩

/-- **Lemma 8.19**, rows: `y C = z` has an integral solution exactly when the row order test
holds (`ord_π(z η) ≥ min_i ord_π(C_i η)` for every column `η`), and then some set `I` of rows of
`C` forms a basis of the left row space of `C` with `z = ∑_{i ∈ I} y_i C_i`, `y_i` integral. -/
theorem integral_rows (C : Matrix (Fin n) (Fin a) (Laur D)) (z : Fin a → Laur D) :
    ((∃ y : Fin n → Laur D, (∀ i, IsIntL (y i)) ∧ y ᵥ* C = z) ↔ RowOrderTest C z) ∧
      (RowOrderTest C z → ∃ I : Finset (Fin n),
        (∀ y : Fin n → Laur D, (∀ i ∉ I, y i = 0) → y ᵥ* C = 0 → y = 0) ∧
        (∀ i, ∃ y : Fin n → Laur D, (∀ i' ∉ I, y i' = 0) ∧ y ᵥ* C = C i) ∧
        ∃ y : Fin n → Laur D, (∀ i ∉ I, y i = 0) ∧ (∀ i, IsIntL (y i)) ∧ y ᵥ* C = z) :=
  ⟨integral_rows_iff C z, integral_rows_basis C z⟩

end Counting.BitStep
