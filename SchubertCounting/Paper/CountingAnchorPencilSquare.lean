module

public import SchubertCounting.Paper.CountingIncidenceOrder

/-!
# Eliminating the update unknowns (Lemma 6.10)

An update square has one unknown and one equation for each block update, and one equation
prescribing each final value read on the chosen rows. Ordered as introduced, the update
equations are triangular in the new unknowns with identity diagonal. Eliminating these
unknowns leaves the square of final values on the chosen rows.

All statements hold over an arbitrary ring `Q`, for blocks as well as for scalars.

* `isUnit_square_iff`: the square is invertible exactly when the pivot minor is.
* `inv_final_column`: the column of the inverse for the equation prescribing the `i`th value is
  the solution times the inverse pivot minor.
* `holderRead_inv`: reading the final unknown at a row gives that row of the full state times
  the inverse pivot minor.
-/

@[expose] public section

namespace Counting.UpdSystem

open Matrix

variable {N m ℓ : ℕ} (U : UpdSystem N m ℓ 0) {Q : Type*} [Ring Q] (q : Fin m → Q)

/-- A strictly lower triangular square matrix is nilpotent. -/
private theorem pow_apply_eq_zero (A : Matrix (Fin m) (Fin m) Q)
    (hA : ∀ i j : Fin m, i ≤ j → A i j = 0) :
    ∀ (k : ℕ) (i j : Fin m), i.val < j.val + k → (A ^ k) i j = 0
  | 0, i, j, h => by
    rw [pow_zero, Matrix.one_apply_ne]
    exact fun e => by subst e; omega
  | k + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l ≤ j
    · rw [hA l j hl, mul_zero]
    · rw [pow_apply_eq_zero A hA k i l (by have := not_le.mp hl; omega), zero_mul]

/-- The block of update equations in the update unknowns is invertible: it is lower
unitriangular. -/
theorem isUnit_stepBlock :
    IsUnit ((U.square q).submatrix (Sum.inl : Fin m → UIdx m ℓ 0) Sum.inl) := by
  let A := (U.square q).submatrix (Sum.inl : Fin m → UIdx m ℓ 0) Sum.inl
  have hN : ∀ i j : Fin m, i ≤ j → (1 - A) i j = 0 := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · rw [Matrix.sub_apply, Matrix.one_apply_ne h.ne]
      change 0 - U.square q (.inl i) (.inl j) = 0
      rw [U.stepBlock_upper_zero q i j h, sub_zero]
    · rw [Matrix.sub_apply, Matrix.one_apply_eq]
      change 1 - U.square q (.inl i) (.inl i) = 0
      rw [U.stepBlock_diag_one q i, sub_self]
  have hnil : IsNilpotent (1 - A) :=
    ⟨m, Matrix.ext fun i j => pow_apply_eq_zero (1 - A) hN m i j (by omega)⟩
  simpa only [sub_sub_cancel] using hnil.isUnit_one_sub

/-- **Elimination of the update unknowns.** Right multiplication by a unitriangular matrix
built from the solution turns the square into a block lower triangular matrix whose last
diagonal block is the pivot minor. -/
theorem square_mul_elim :
    let S := (U.square q).submatrix (rowIndexEquiv m ℓ) (rowIndexEquiv m ℓ)
    let V : Matrix (Fin m) (Fin ℓ) Q := fun t j => U.sol q (.inl t) j
    S * fromBlocks 1 V 0 1 = fromBlocks S.toBlocks₁₁ 0 S.toBlocks₂₁ (U.pivMinor q) := by
  intro S V
  conv_lhs => rw [← fromBlocks_toBlocks S]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
  congr 1
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.mul_apply]
    change (∑ t : Fin m, U.square q (.inl i) (.inl t) * U.sol q (.inl t) j) +
      U.square q (.inl i) (.inr (.inl j)) = 0
    rw [U.sum_update_solution]
    exact U.square_mul_sol q (.inl i) j
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.mul_apply]
    change (∑ t : Fin m, U.square q (Sum.inr (Sum.inl i)) (.inl t) * U.sol q (.inl t) j) +
      U.square q (Sum.inr (Sum.inl i)) (.inr (.inl j)) = U.pivMinor q i j
    rw [U.sum_update_solution]
    exact U.square_mul_sol q (Sum.inr (Sum.inl i)) j

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A block lower triangular matrix with invertible first diagonal block is invertible exactly
when its second diagonal block is, over any ring. -/
theorem isUnit_fromBlocks_lower_iff {A : Matrix α α Q} (C : Matrix β α Q) (P : Matrix β β Q)
    (hA : IsUnit A) : IsUnit (fromBlocks A 0 C P) ↔ IsUnit P := by
  obtain ⟨a, rfl⟩ := hA
  constructor
  · rintro ⟨w, hw⟩
    let W : Matrix (α ⊕ β) (α ⊕ β) Q := (w⁻¹).val
    have h₁ : fromBlocks a.val 0 C P * W = 1 := by rw [← hw]; exact w.mul_inv
    have h₂ : W * fromBlocks a.val 0 C P = 1 := by rw [← hw]; exact w.inv_mul
    rw [← fromBlocks_toBlocks W, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h₁ h₂
    simp only [Matrix.zero_mul, zero_add, add_zero, Matrix.mul_zero] at h₁ h₂
    have h₁₂ : W.toBlocks₁₂ = 0 := by
      have := congrArg (fun M => (a⁻¹).val * M) h₁.2.1
      simpa only [← Matrix.mul_assoc, a.inv_mul, Matrix.one_mul, Matrix.mul_zero] using this
    simp only [h₁₂, Matrix.mul_zero, zero_add] at h₁
    exact ⟨⟨P, _, h₁.2.2.2, h₂.2.2.2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨⟨fromBlocks a.val 0 C p.val,
      fromBlocks (a⁻¹).val 0 (-((p⁻¹).val * C * (a⁻¹).val)) (p⁻¹).val, ?_, ?_⟩, rfl⟩
    · rw [fromBlocks_multiply, ← fromBlocks_one]
      simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Units.mul_inv,
        Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.one_mul, add_neg_cancel, neg_zero]
    · rw [fromBlocks_multiply, ← fromBlocks_one]
      simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Units.inv_mul,
        Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, neg_add_cancel]

private theorem isUnit_submatrix_equiv_of {γ δ : Type*} [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ] (f : γ ≃ δ) (X : Matrix δ δ Q) (hX : IsUnit X) :
    IsUnit (X.submatrix f f) := by
  obtain ⟨x, hx⟩ := hX
  refine ⟨⟨X.submatrix f f, (x⁻¹).val.submatrix f f, ?_, ?_⟩, rfl⟩
  · rw [submatrix_mul_equiv, ← hx, x.mul_inv, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, ← hx, x.inv_mul, submatrix_one_equiv]

/-- Reindexing a square matrix by an equivalence preserves invertibility, over any ring. -/
theorem isUnit_submatrix_equiv_iff (e : α ≃ β) (M : Matrix β β Q) :
    IsUnit (M.submatrix e e) ↔ IsUnit M := by
  refine ⟨fun h => ?_, isUnit_submatrix_equiv_of e M⟩
  have := isUnit_submatrix_equiv_of e.symm _ h
  rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at this

/-- **Fullness.** The update square is invertible exactly when the pivot minor is. -/
theorem isUnit_square_iff : IsUnit (U.square q) ↔ IsUnit (U.pivMinor q) := by
  let S := (U.square q).submatrix (rowIndexEquiv m ℓ) (rowIndexEquiv m ℓ)
  let V : Matrix (Fin m) (Fin ℓ) Q := fun t j => U.sol q (.inl t) j
  let T : (Matrix (Fin m ⊕ Fin ℓ) (Fin m ⊕ Fin ℓ) Q)ˣ :=
    ⟨fromBlocks 1 V 0 1, fromBlocks 1 (-V) 0 1, by simp [fromBlocks_multiply],
      by simp [fromBlocks_multiply]⟩
  rw [← isUnit_submatrix_equiv_iff (rowIndexEquiv m ℓ), ← Units.isUnit_mul_units S T]
  change IsUnit (S * fromBlocks 1 V 0 1) ↔ _
  rw [U.square_mul_elim q]
  exact isUnit_fromBlocks_lower_iff _ _ (U.isUnit_stepBlock q)

variable {q}

/-- **The columns of the final equations.** If the square and the pivot minor are invertible,
the column of the inverse for the equation prescribing the `i`th final value is the solution
times the inverse pivot minor. -/
theorem inv_final_column (S : (Matrix (UIdx m ℓ 0) (UIdx m ℓ 0) Q)ˣ) (hS : S.val = U.square q)
    (P : (Matrix (Fin ℓ) (Fin ℓ) Q)ˣ) (hP : P.val = U.pivMinor q) (x : UIdx m ℓ 0) (i : Fin ℓ) :
    (S⁻¹).val x (Sum.inr (Sum.inl i)) = (U.sol q * (P⁻¹).val) x i := by
  let J : Matrix (UIdx m ℓ 0) (Fin ℓ) Q := fun y j => if y = .inr (.inl j) then 1 else 0
  have hSol : U.square q * U.sol q = J * U.pivMinor q := by
    refine Matrix.ext fun y j => ?_
    rw [U.square_mul_sol q y j, Matrix.mul_apply]
    rcases y with t | i' | o
    · simp [J]
    · simp [J]
    · exact o.elim0
  have hG : (S : Matrix _ _ Q) * (U.sol q * (P⁻¹).val) = J := by
    rw [← Matrix.mul_assoc, hS, hSol, Matrix.mul_assoc, ← hP, P.mul_inv, Matrix.mul_one]
  have hInv : (U.sol q * (P⁻¹).val) = (S⁻¹).val * J := by
    rw [← hG, ← Matrix.mul_assoc, S.inv_mul, Matrix.one_mul]
  rw [hInv, Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (Sum.inl i))]
  · simp [J]
  · intro y _ hy
    simp [J, hy]
  · simp

/-- **Reading the final unknown at a row.** The holder of row `r` after all updates, read in the
column of the `i`th final equation (zero if row `r` never holds an unknown), is entry `(r, i)`
of the full state times the inverse pivot minor. -/
theorem holderRead_inv (S : (Matrix (UIdx m ℓ 0) (UIdx m ℓ 0) Q)ˣ) (hS : S.val = U.square q)
    (P : (Matrix (Fin ℓ) (Fin ℓ) Q)ˣ) (hP : P.val = U.pivMinor q) (r : Fin N) (i : Fin ℓ) :
    (U.ver m r).elim 0 (fun y => (S⁻¹).val y (Sum.inr (Sum.inl i))) =
      (U.state q m * (P⁻¹).val) r i := by
  rw [Matrix.mul_apply]
  simp_rw [U.state_eq_holder q le_rfl r]
  rcases hv : U.ver m r with _ | y
  · simp [holderVal]
  · simp only [holderVal, Option.elim_some]
    rw [U.inv_final_column S hS P hP y i, Matrix.mul_apply]

end Counting.UpdSystem
