module

public import SchubertCounting.Paper.CountingBitStep3Recover

/-! # Example 8.14: recovering the products from the probe tuple

The pencil in one variable of size `a = 2` with `A_0 = 0` and
`A_1 = [[π^j, -π^{2j}], [0, π^j]]` (`probeExPencil j`), with `r = 1`, `c = 2`
(`η_r = e_1^T`, `η_c = e_2`; the indices are `0, 1` in Lean).

* (8.15) `probeEx_eval`, `probeEx_isUnit_iff`, `probeEx_inverse`: for a tuple `Z = (Z_1)`,
  `A(Z) = A_1 ⊗ Z_1` is invertible exactly when `Z_1` is, and then
  `A(Z)⁻¹ = [[π^{-j}, 1], [0, π^{-j}]] ⊗ Z_1⁻¹`.
* For the tuple `T = (T_1)`: `T_1` is invertible when `A(T)` is; the probe matrix `S_1` has the
  blocks `[[T_1, E_{ee}, T_1 E_{ee}], [0, T_1, 0], [0, 0, T_1]]` and is invertible;
  `A(S)⁻¹_{1,2} = S_1⁻¹` has minimum entry order `0` and `A(S)⁻¹_{2,2} = π^{-j} S_1⁻¹` has
  minimum entry order `-j`.
* `R = (1, π^{-j})^T e^T T_1⁻¹` and `C = T_1⁻¹ e (π^{-j}, 1)`; the products are
  `e_1^T R = e^T T_1⁻¹`, `C e_2 = T_1⁻¹ e`, `C A_0 R = 0`, `C A_1 R = T_1⁻¹ E_{ee} T_1⁻¹`, and
  the first block row of `S_1⁻¹` is `(T_1⁻¹, -T_1⁻¹ E_{ee} T_1⁻¹, -E_{ee} T_1⁻¹)`, from which
  `probeRead` recovers `C A_1 R` and `C A_0 R = 0`.

The text computes `A(𝖦)⁻¹_{1,2} = 𝖦_1⁻¹` over the centre of `𝔅(𝖦)`; the same computation is
carried out here at the tuples `T` and `S` over `K`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields FixedJoin Preserve CentralMultivar

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {n : ℕ}

local notation "alg" => algebraMap K (Laur D)

section General

variable {m a : ℕ}

/-- **(8.11)** For `η_c = e_c`, the entries of `R` are those of
`(Id_a ⊗ e^T) A(T)⁻¹ (e_c ⊗ Id_n)`. -/
theorem rowBlock_single (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (c : Fin a) (e : Fin n) (u : Fin a) (x : Fin n) :
    rowBlock A T (Pi.single c 1) e u x = Ring.inverse (tensMat A (optLetter T)) (u, e) (c, x) := by
  simp [rowBlock, rightSlice, repeatCol, Matrix.mul_apply, Fintype.sum_prod_type,
    Pi.single_apply, mul_ite]

/-- **(8.11)** For `η_r = e_r^T`, the entries of `C` are those of
`(e_r^T ⊗ Id_n) A(T)⁻¹ (Id_a ⊗ e)`. -/
theorem colBlock_single (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (r : Fin a) (e : Fin n) (x : Fin n) (u : Fin a) :
    colBlock A T (Pi.single r 1) e x u = Ring.inverse (tensMat A (optLetter T)) (r, x) (u, e) := by
  simp [colBlock, leftSlice, repeatRow, Matrix.mul_apply, Fintype.sum_prod_type,
    Pi.single_apply, ite_mul]

/-- `B ⊗ Z` for a matrix `B` over `𝔅(π)` and a matrix `Z` over `K` (pencil index first). -/
def kronLaur (B : Matrix (Fin a) (Fin a) (Laur D)) {p : ℕ} (Z : Matrix (Fin p) (Fin p) K) :
    Matrix (Fin a × Fin p) (Fin a × Fin p) (Laur D) :=
  Matrix.of fun x y => B x.1 y.1 * alg (Z x.2 y.2)

/-- `(B ⊗ Z)(B' ⊗ Z') = B B' ⊗ Z Z'`, since `K` is central. -/
theorem kronLaur_mul {p : ℕ} (B B' : Matrix (Fin a) (Fin a) (Laur D))
    (Z Z' : Matrix (Fin p) (Fin p) K) :
    kronLaur B Z * kronLaur B' Z' = kronLaur (B * B') (Z * Z') := by
  refine Matrix.ext fun x y => ?_
  simp only [kronLaur, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (alg (Z x.2 z)), Algebra.commutes (Z x.2 z) (B' u y.1), mul_assoc]

/-- `1 ⊗ 1 = 1`. -/
theorem kronLaur_one {p : ℕ} :
    kronLaur (1 : Matrix (Fin a) (Fin a) (Laur D)) (1 : Matrix (Fin p) (Fin p) K) = 1 := by
  refine Matrix.ext fun x y => ?_
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;>
    simp [kronLaur, Matrix.one_apply, h1, h2, Prod.ext_iff]

end General

/-- The coefficient `A_1 = [[π^j, -π^{2j}], [0, π^j]]` of Example 8.14. -/
def probeExA1 (j : ℤ) : Matrix (Fin 2) (Fin 2) (Laur D) :=
  !![piPow j, -piPow (2 * j); 0, piPow j]

/-- The matrix `[[π^{-j}, 1], [0, π^{-j}]]`, the inverse of `A_1`. -/
def probeExB (j : ℤ) : Matrix (Fin 2) (Fin 2) (Laur D) :=
  !![piPow (-j), 1; 0, piPow (-j)]

/-- **Example 8.14**: the affine linear pencil in one variable with `A_0 = 0` and `A_1`. -/
def probeExPencil (j : ℤ) : Option (Fin 1) → Matrix (Fin 2) (Fin 2) (Laur D) :=
  fun i => i.elim 0 fun _ => probeExA1 j

private theorem piPow_two_mul' (j : ℤ) : (piPow (2 * j) : Laur D) = piPow j * piPow j := by
  rw [piPow_mul, two_mul]

private theorem piPow_mul_neg' (j : ℤ) : (piPow j : Laur D) * piPow (-j) = 1 := by
  rw [piPow_mul, add_neg_cancel, piPow_zero]

private theorem piPow_neg_mul' (j : ℤ) : (piPow (-j) : Laur D) * piPow j = 1 := by
  rw [piPow_mul, neg_add_cancel, piPow_zero]

/-- `A_1 B = 1`. -/
theorem probeExA1_mul_B (j : ℤ) : probeExA1 (D := D) j * probeExB j = 1 := by
  refine Matrix.ext fun x y => ?_
  fin_cases x <;> fin_cases y <;>
    simp [probeExA1, probeExB, Matrix.mul_apply, Fin.sum_univ_two, piPow_two_mul', piPow_mul_neg']
  have hn : ∀ x y : Laur D, -x * y = -(x * y) := fun x y => neg_mul x y
  have hc : ∀ x : Laur D, x + -x = 0 := fun x => add_neg_cancel x
  rw [hn, mul_assoc, piPow_mul_neg', mul_one, hc]

/-- `B A_1 = 1`. -/
theorem probeExB_mul_A1 (j : ℤ) : probeExB (D := D) j * probeExA1 j = 1 := by
  refine Matrix.ext fun x y => ?_
  fin_cases x <;> fin_cases y <;>
    simp [probeExA1, probeExB, Matrix.mul_apply, Fin.sum_univ_two, piPow_two_mul', piPow_neg_mul']
  have hn : ∀ x y : Laur D, x * -y = -(x * y) := fun x y => mul_neg x y
  have hc : ∀ x : Laur D, -x + x = 0 := fun x => neg_add_cancel x
  rw [hn, ← mul_assoc, piPow_neg_mul', one_mul, hc]

variable {p : ℕ}

/-- **(8.15)** `A(Z) = A_1 ⊗ Z_1` for a tuple `Z = (Z_1)`. -/
theorem probeEx_eval (j : ℤ) (Z : Fin 1 → Matrix (Fin p) (Fin p) K) :
    tensMat (probeExPencil (D := D) j) (optLetter Z) = kronLaur (probeExA1 j) (Z 0) := by
  refine Matrix.ext fun x y => ?_
  simp [tensMat, kronLaur, probeExPencil, optLetter]

/-- **(8.15)** If `Z_1` is invertible, `A(Z)⁻¹ = [[π^{-j}, 1], [0, π^{-j}]] ⊗ Z_1⁻¹`. -/
theorem probeEx_inverse (j : ℤ) (Z : Fin 1 → Matrix (Fin p) (Fin p) K) (hZ : IsUnit (Z 0)) :
    Ring.inverse (tensMat (probeExPencil (D := D) j) (optLetter Z)) =
      kronLaur (probeExB j) (Ring.inverse (Z 0)) := by
  have h1 : kronLaur (probeExA1 (D := D) j) (Z 0) *
      kronLaur (probeExB j) (Ring.inverse (Z 0)) = 1 := by
    rw [kronLaur_mul, probeExA1_mul_B, Ring.mul_inverse_cancel _ hZ, kronLaur_one]
  have h2 : kronLaur (probeExB (D := D) j) (Ring.inverse (Z 0)) *
      kronLaur (probeExA1 j) (Z 0) = 1 := by
    rw [kronLaur_mul, probeExB_mul_A1, Ring.inverse_mul_cancel _ hZ, kronLaur_one]
  rw [probeEx_eval]
  exact Ring.inverse_unit ⟨_, _, h1, h2⟩

/-- **(8.15)** `A(Z)` is invertible exactly when `Z_1` is. -/
theorem probeEx_isUnit_iff (j : ℤ) (Z : Fin 1 → Matrix (Fin p) (Fin p) K) :
    IsUnit (tensMat (probeExPencil (D := D) j) (optLetter Z)) ↔ IsUnit (Z 0) := by
  constructor
  · intro hA
    by_contra hZ
    have hdet : (Z 0).det = 0 := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hZ
      exact hZ
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let w : Fin 2 × Fin p → Laur D := fun q => alg (v q.2)
    have hw : tensMat (probeExPencil (D := D) j) (optLetter Z) *ᵥ w = 0 := by
      rw [probeEx_eval]
      funext q
      have hz : ∑ x, alg (Z 0 q.2 x) * alg (v x) = 0 := by
        have := congrArg alg (congrFun hv q.2)
        simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using this
      simp only [Matrix.mulVec, dotProduct, kronLaur, Matrix.of_apply, w, Fintype.sum_prod_type,
        Pi.zero_apply, mul_assoc, ← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero]
    obtain ⟨u, hu⟩ := hA
    have hw0 : w = 0 := by
      rw [← Matrix.one_mulVec w, ← u.inv_mul, ← Matrix.mulVec_mulVec, hu, hw,
        Matrix.mulVec_zero]
    apply hv0
    funext x
    have h := congrFun hw0 (0, x)
    exact (algebraMap K (Laur D)).injective (by simpa [w] using h)
  · intro hZ
    have h1 : kronLaur (probeExA1 (D := D) j) (Z 0) *
      kronLaur (probeExB j) (Ring.inverse (Z 0)) = 1 := by
      rw [kronLaur_mul, probeExA1_mul_B, Ring.mul_inverse_cancel _ hZ, kronLaur_one]
    rw [probeEx_eval]
    exact ⟨⟨_, _, h1, Counting.mul_eq_one_comm_of_divisionRing h1⟩, rfl⟩

variable (T : Fin 1 → Matrix (Fin n) (Fin n) K) (e : Fin n) (j : ℤ)

/-- **Example 8.14**: the blocks of `S_1` are `[[T_1, E_{ee}, T_1 E_{ee}], [0, T_1, 0],
[0, 0, T_1]]`. -/
theorem probeEx_blocks :
    probeBlock T e 0 = fun j k => ![![T 0, Matrix.single e e 1, T 0 * Matrix.single e e 1],
      ![0, T 0, 0], ![0, 0, T 0]] j k := by
  funext j k
  fin_cases j <;> fin_cases k <;> simp [probeBlock, probeCol]

variable (K) in
/-- The pencil `A_0 = 0`, `A_1 = 1` of size `1` over `K`, with `A(Z) = Z_1`. -/
private def idPencil : Option (Fin 1) → Matrix (Fin 1) (Fin 1) K := fun i => i.elim 0 fun _ => 1

omit [Algebra K D] in
private theorem idPencil_isUnit_iff {q : ℕ} (Z : Fin 1 → Matrix (Fin q) (Fin q) K) :
    IsUnit (tensMat (idPencil K) (optLetter Z)) ↔ IsUnit (Z 0) := by
  have h : tensMat (idPencil K) (optLetter Z) =
      (Z 0).submatrix (Equiv.uniqueProd (Fin q) (Fin 1)) (Equiv.uniqueProd (Fin q) (Fin 1)) := by
    refine Matrix.ext fun x y => ?_
    have hxy : x.1 = y.1 := Subsingleton.elim _ _
    simp [tensMat, idPencil, optLetter, hxy]
  rw [h, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_submatrix_equiv_self]

omit [Algebra K D] in
/-- **Example 8.14**: `S_1` is invertible when `T_1` is (block upper triangularity, here from
Lemma 8.16 for the pencil `A(Z) = Z_1`). -/
theorem probeEx_probe_isUnit (hT : IsUnit (T 0)) : IsUnit (probeTuple T e 0) :=
  (idPencil_isUnit_iff _).mp
    ((probe_isUnit_iff (idPencil K) T e).mpr ((idPencil_isUnit_iff T).mpr hT))

end

end Counting.BitStep
