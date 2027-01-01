module

public import SchubertCounting.Paper.CountingBitStep3BoundSchur

/-! # Lemma 8.3 (the bit bound) for a tuple passing the square test

Let `T` satisfy the conclusion of Proposition 7.40 for the size bound `s ≥ 1` at the generic size
`H > 0` (`SquareTest`), with `𝔅_F` free over `𝔅` on elements commuting with `𝔅`.
The proof of Lemma 8.3:

1. the substitution `𝖦_i ↦ π^{ε_i - ε_0} 𝖦_i` gives the invertibility of `A_ε(𝖦)` and the
   simultaneous vanishing of the two products (`bit_subst`);
2. if both products are nonzero, `η_r` and `η_c` are nonzero, and bases are chosen with
   `η_r = e_a^T` and `η_c = e_a` (`exists_row_last`, `exists_col_last`); the same bases serve
   for `A_ε` (`bitPencil_change`), and the products become `A(𝖦)⁻¹_{a,a}`, `A_ε(𝖦)⁻¹_{a,a}`;
3. by Proposition 7.48 at `S = T`, `A(T)⁻¹_{a,a}` has minimum entry order `δ` and invertible
   initial matrix, so (8.7) gives `h_* δ = orddet L(T) - orddet A(T)`, and likewise for `A_ε`
   and `L_ε` (`complement_order`);
4. by (8.5) and (8.6) for `A` and `L`, the two orders on the right increase by amounts in
   `[0, (a-1) h_*]` and `[0, a h_*]`.
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields CentralMultivar FixedJoin Preserve

noncomputable section

variable {D : Type} [DivisionRing D] {K : Type*} [Field K] [Algebra K D] {D₀ : Type*}
  [DivisionRing D₀] {m a n s H : ℕ}

/-- A nonzero row is the last coordinate functional `e_k^T` in a suitable basis: some invertible
`Q` has `η_r Q = e_k^T`. -/
theorem exists_row_last {c : ℕ} {v : Fin c → Laur D} (hv : v ≠ 0) (k : Fin c) :
    ∃ Q : Matrix (Fin c) (Fin c) (Laur D), IsUnit Q ∧ Matrix.vecMul v Q = Pi.single k 1 := by
  classical
  obtain ⟨j, hj, k₀, hk₀⟩ := exists_normalize hv
  obtain ⟨G, hG, hGrow⟩ := Preserve.exists_intUnit_row (fun i => piPow j * v i) hj hk₀ k
  let d : Fin c → Laur D := fun i => if i = k then piPow (-j) else 1
  let d' : Fin c → Laur D := fun i => if i = k then piPow j else 1
  have hd : IsUnit (diagonal d) := ⟨⟨diagonal d, diagonal d', by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = k <;> simp [d, d', hi, piPow_mul, piPow_zero], by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = k <;> simp [d, d', hi, piPow_mul, piPow_zero]⟩, rfl⟩
  have hG₁ : IsUnit (diagonal d * G) := hd.mul hG.isOrdDet.isUnit
  have hrow : Matrix.vecMul (Pi.single k 1) (diagonal d * G) = v := by
    rw [Matrix.single_one_vecMul]
    funext l
    change (diagonal d * G) k l = v l
    rw [diagonal_mul, hGrow]
    simp [d, ← mul_assoc, piPow_mul, piPow_zero]
  refine ⟨Ring.inverse (diagonal d * G), hG₁.ringInverse, ?_⟩
  rw [← hrow, Matrix.vecMul_vecMul, Ring.mul_inverse_cancel _ hG₁, Matrix.vecMul_one]

/-- A nonzero column is the last basis vector `e_k` in a suitable basis: some invertible `P` has
`P η_c = e_k`. -/
theorem exists_col_last {c : ℕ} {v : Fin c → Laur D} (hv : v ≠ 0) (k : Fin c) :
    ∃ P : Matrix (Fin c) (Fin c) (Laur D), IsUnit P ∧ P *ᵥ v = Pi.single k 1 := by
  classical
  obtain ⟨j, hj, k₀, hk₀⟩ := exists_normalize hv
  obtain ⟨G, hG, hGcol⟩ := Preserve.exists_intUnit_col (fun i => piPow j * v i) hj hk₀ k
  let d : Fin c → Laur D := fun i => if i = k then piPow (-j) else 1
  let d' : Fin c → Laur D := fun i => if i = k then piPow j else 1
  have hd : IsUnit (diagonal d) := ⟨⟨diagonal d, diagonal d', by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = k <;> simp [d, d', hi, piPow_mul, piPow_zero], by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : i = k <;> simp [d, d', hi, piPow_mul, piPow_zero]⟩, rfl⟩
  have hG₁ : IsUnit (G * diagonal d) := hG.isOrdDet.isUnit.mul hd
  have hcol : (G * diagonal d) *ᵥ Pi.single k 1 = v := by
    rw [Matrix.mulVec_single_one]
    funext l
    change (G * diagonal d) l k = v l
    rw [mul_diagonal, hGcol]
    simp only [d, ite_true]
    rw [mul_assoc, ← piPow_comm (-j) (v l), ← mul_assoc, piPow_mul, add_neg_cancel, piPow_zero,
      one_mul]
  refine ⟨Ring.inverse (G * diagonal d), hG₁.ringInverse, ?_⟩
  rw [← hcol, Matrix.mulVec_mulVec, Ring.inverse_mul_cancel _ hG₁, Matrix.one_mulVec]

private theorem repeatRow_zero {α : Type*} [DecidableEq α] {R : Type*}
    [DivisionRing R] : (repeatRow (fun _ : Fin a => (0 : R)) : Matrix α (Fin a × α) R) = 0 := by
  refine Matrix.ext fun x y => ?_
  simp [repeatRow]

private theorem repeatCol_zero {α : Type*} [DecidableEq α] {R : Type*}
    [DivisionRing R] : (repeatCol (fun _ : Fin a => (0 : R)) : Matrix (Fin a × α) α R) = 0 := by
  refine Matrix.ext fun x y => ?_
  simp [repeatCol]

/-- The product of Lemma 8.3 vanishes for the zero row. -/
theorem genOut_zero_row (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (ηc : Fin a → Laur D) : genOut A H 0 ηc = 0 := by
  simp only [genOut, outMat, Pi.zero_apply, map_zero, repeatRow_zero, Matrix.zero_mul]

/-- The product of Lemma 8.3 vanishes for the zero column. -/
theorem genOut_zero_col (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (ηr : Fin a → Laur D) : genOut A H ηr 0 = 0 := by
  simp only [genOut, outMat, Pi.zero_apply, map_zero, repeatCol_zero, Matrix.mul_zero]

/-- In bases with `η_r Q = e_a^T` and `P η_c = e_a`, the product at `T` is the last diagonal block
of the inverse of `(P A Q)(T)`. -/
theorem tupOut_eq_lastBlock {b : ℕ}
    (A : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur D))
    (T : Fin m → Matrix (Fin n) (Fin n) K) (hA : IsUnit (tensMat A (optLetter T)))
    {P Q : Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur D)} (hP : IsUnit P) (hQ : IsUnit Q)
    {ηr ηc : Fin (b + 1) → Laur D} (hr : Matrix.vecMul ηr Q = Pi.single (Fin.last b) 1)
    (hc : P *ᵥ ηc = Pi.single (Fin.last b) 1) :
    tupOut A T ηr ηc = lastBlock (Ring.inverse (tensMat (fun i => P * A i * Q) (optLetter T))) := by
  rw [tupOut, ← outMat_change hA hP hQ ηr ηc, hr, hc, ← tensMat_change_base, outMat_last]

/-- **Lemma 8.3 (the bit bound)** for a tuple `T` passing the square test of Proposition 7.40 for
the size bound `s ≥ 1` at size `H > 0`, with `𝔅_F` free over `𝔅` on elements commuting with `𝔅`.
Let `A` be an affine linear pencil of size `1 ≤ a ≤ s` over `𝔅(π)` with `A(𝖦)` invertible. For
every `ε ∈ {0,1}^{m+1}`, `A_ε(𝖦)` is invertible, and for every row `η_r` and column `η_c` the
products `(η_r ⊗ Id) A(𝖦)⁻¹ (η_c ⊗ Id)` and `(η_r ⊗ Id) A_ε(𝖦)⁻¹ (η_c ⊗ Id)` are both zero or
have minimum entry orders differing by at most `a`. -/
theorem bit_bound_at {e₀ : D →+* D₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : SquareTest e₀ T s H) (hs : 1 ≤ s) (hH : 0 < H)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ha : 1 ≤ a) (has : a ≤ s)
    (hA : IsUnit (genEval A H)) (ε : Option (Fin m) → Bool) :
    IsUnit (genEval (bitPencil ε A) H) ∧ ∀ ηr ηc : Fin a → Laur D,
      (genOut (bitPencil ε A) H ηr ηc = 0 ↔ genOut A H ηr ηc = 0) ∧
      (genOut A H ηr ηc ≠ 0 → ∃ d d' : ℤ, minOrd (genOut A H ηr ηc) = d ∧
        minOrd (genOut (bitPencil ε A) H ηr ηc) = d' ∧ |d' - d| ≤ a) := by
  obtain ⟨hA', hzero⟩ := bit_subst ε hA
  refine ⟨hA', fun ηr ηc => ⟨hzero ηr ηc, fun hne => ?_⟩⟩
  have hne' : genOut (bitPencil ε A) H ηr ηc ≠ 0 := fun h => hne ((hzero ηr ηc).1 h)
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hn := hT.size_pos hs hH
  -- nonzero row and column, and the bases of the proof
  have hr0 : ηr ≠ 0 := fun h => hne (by rw [h, genOut_zero_row])
  have hc0 : ηc ≠ 0 := fun h => hne (by rw [h, genOut_zero_col])
  obtain ⟨Q, hQ, hQr⟩ := exists_row_last hr0 (Fin.last b)
  obtain ⟨P, hP, hPc⟩ := exists_col_last hc0 (Fin.last b)
  set A₁ : Option (Fin m) → Matrix (Fin (b + 1)) (Fin (b + 1)) (Laur D) :=
    fun i => P * A i * Q with hA₁
  -- Proposition 7.48 at `S = T`, for `A` and for `A_ε`
  have h51 := preservation_outOrders_at he hT hH hn T (fun _ _ _ h => h) A ha has hA ηr ηc
  have h51' := preservation_outOrders_at he hT hH hn T (fun _ _ _ h => h) (bitPencil ε A) ha
    has hA' ηr ηc
  have hAT : IsUnit (tensMat A (optLetter T)) := h51.1
  have hA'T : IsUnit (tensMat (bitPencil ε A) (optLetter T)) := h51'.1
  have hmin : minOrd (genOut A H ηr ηc) = minOrd (tupOut A T ηr ηc) := h51.2.2.1
  have hmin' : minOrd (genOut (bitPencil ε A) H ηr ηc) =
      minOrd (tupOut (bitPencil ε A) T ηr ηc) := h51'.2.2.1
  have hI : IsUnit (initMat (tupOut A T ηr ηc)) := (h51.2.2.2.2 hne).2.1
  have hI' : IsUnit (initMat (tupOut (bitPencil ε A) T ηr ηc)) := (h51'.2.2.2.2 hne').2.1
  -- the products at `T` are the last diagonal blocks
  have hB := tupOut_eq_lastBlock A T hAT hP hQ hQr hPc
  have hB' := tupOut_eq_lastBlock (bitPencil ε A) T hA'T hP hQ hQr hPc
  rw [bitPencil_change] at hB'
  have hA₁T : IsUnit (tensMat A₁ (optLetter T)) := by
    rw [hA₁, tensMat_change_base]
    exact ((isUnit_kronId hP).mul hAT).mul (isUnit_kronId hQ)
  have hA₁'T : IsUnit (tensMat (bitPencil ε A₁) (optLetter T)) := by
    rw [hA₁, ← bitPencil_change, tensMat_change_base]
    exact ((isUnit_kronId hP).mul hA'T).mul (isUnit_kronId hQ)
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp (minOrd_ne_top hne)
  obtain ⟨δ', hδ'⟩ := WithTop.ne_top_iff_exists.mp (minOrd_ne_top hne')
  refine ⟨δ, δ', hδ.symm, hδ'.symm, ?_⟩
  obtain ⟨d, hd⟩ := exists_isOrdDet hA₁T
  obtain ⟨d', hd'⟩ := exists_isOrdDet hA₁'T
  -- `h_* δ = orddet L(T) - orddet A(T)` and the same for `A_ε`
  have hL := complement_order A₁ T hd (by rw [← hB, ← hmin, ← hδ]) (hB ▸ hI)
  have hL' := complement_order (bitPencil ε A₁) T hd' (by rw [← hB', ← hmin', ← hδ']) (hB' ▸ hI')
  rw [delLast_bitPencil] at hL'
  -- (8.5) and (8.6) for `A` and for `L`
  have h1 := bit_det_le_at he hT.tuple A₁ has ε hd hd'
  have h2 := bit_det_upper_at he hT.tuple A₁ has ε hd hd'
  have h3 := bit_det_le_at he hT.tuple (delLast A₁) (by omega) ε hL hL'
  have h4 := bit_det_upper_at he hT.tuple (delLast A₁) (by omega) ε hL hL'
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  push_cast at h2 h4 ⊢
  have hu : (n : ℤ) * (δ' - δ) ≤ n * (b + 1) := by nlinarith
  have hl : (n : ℤ) * (-(b + 1)) ≤ n * (δ' - δ) := by nlinarith
  exact abs_le.mpr ⟨le_of_mul_le_mul_left hl hn', le_of_mul_le_mul_left hu hn'⟩

/-- **Lemma 8.3** for every pencil of size `a` at once (`BitBound`). -/
theorem bitBound_at {e₀ : D →+* D₀} (he : HasCentralBasis e₀)
    {T : Fin m → Matrix (Fin n) (Fin n) K} (hT : SquareTest e₀ T s H) (hs : 1 ≤ s) (hH : 0 < H)
    (ha : 1 ≤ a) (has : a ≤ s) : BitBound D m H a :=
  fun A ε hA => bit_bound_at he hT hs hH A ha has hA ε

end

end Counting.BitStep
