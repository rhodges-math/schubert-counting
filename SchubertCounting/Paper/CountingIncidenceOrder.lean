module

public import SchubertCounting.Paper.CountingDetOrderBlocks
public import SchubertCounting.Paper.CountingCompletionPrefixDet
public import SchubertCounting.Paper.CountingIncidenceRealize

/-!
# Determinant order of an incidence row square

The block of update equations is lower unitriangular. Eliminating its
variables gives the incidence row square, with its determinant order preserved
also when the incidence row square is singular.
-/

@[expose] public section

namespace Counting

open Matrix CostChange

namespace UpdSystem

variable {N m ℓ : ℕ} (U : UpdSystem N m ℓ 0)

/-- The version and input indices when there are no auxiliary observations. -/
def rowIndexEquiv (m ℓ : ℕ) : Fin m ⊕ Fin ℓ ≃ UIdx m ℓ 0 where
  toFun := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  invFun
    | .inl i => .inl i
    | .inr (.inl j) => .inr j
    | .inr (.inr o) => o.elim0
  left_inv := by rintro (i | j) <;> rfl
  right_inv := by rintro (i | j | o); exacts [rfl, rfl, o.elim0]

variable {R : Type*} [Ring R]

/-- The block on the version variables has zero entries above the diagonal. -/
theorem stepBlock_upper_zero (q : Fin m → R) (i j : Fin m) (hij : i < j) :
    U.square q (.inl i) (.inl j) = 0 := by
  have h : i.val ≤ j.val := hij.le
  simp only [square, entry]
  rw [ite_eq_right (fun e => hij.ne (Sum.inl_injective e).symm),
    ite_eq_right (U.ver_ne_inl h), ite_eq_right (U.ver_ne_inl h)]
  rfl

/-- Each version equation has coefficient one on its own variable. -/
theorem stepBlock_diag_one (q : Fin m → R) (i : Fin m) :
    U.square q (.inl i) (.inl i) = 1 := by
  simp [square, entry, UEntry.eval]

/-- Separate the update-version columns from the original source columns. -/
theorem sum_update_solution (q : Fin m → R) (r : UIdx m ℓ 0) (j : Fin ℓ) :
      (∑ t : Fin m, U.square q r (.inl t) * U.sol q (.inl t) j) +
        U.square q r (.inr (.inl j)) = (U.square q * U.sol q) r j := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, sol, mul_ite, Finset.sum_ite_eq']

variable {D : Type*} [DivisionRing D]

/-- The square block on the update variables is lower unitriangular and has order zero. -/
theorem updateBlock_order_zero (q : Fin m → Laur D) :
    IsOrdDet ((U.square q).submatrix (Sum.inl : Fin m → UIdx m ℓ 0) Sum.inl) 0 := by
  let A := (U.square q).submatrix (Sum.inl : Fin m → UIdx m ℓ 0) Sum.inl
  change IsOrdDet A 0
  have htri : ∀ i j, i < j → A i j = 0 := U.stepBlock_upper_zero q
  have hdiag : ∀ i, A i i = piPow (0 : ℤ) := by
    intro i
    rw [piPow_zero]
    exact U.stepBlock_diag_one q i
  simpa only [Finset.sum_const_zero] using isOrdDet_lowerTri A (fun _ => 0) htri hdiag

/-- Eliminating all added column versions preserves the determinant order of the pivot minor. -/
theorem detOrder_square (q : Fin m → Laur D) :
    detOrder (U.square q) = detOrder (U.pivMinor q) := by
  let Q := (U.square q).submatrix (rowIndexEquiv m ℓ) (rowIndexEquiv m ℓ)
  let A := Q.toBlocks₁₁
  let C := Q.toBlocks₂₁
  let V : Matrix (Fin m) (Fin ℓ) (Laur D) := fun t j => U.sol q (.inl t) j
  have hA : IsOrdDet A 0 := U.updateBlock_order_zero q
  have hm : Q * fromBlocks 1 V 0 1 = fromBlocks A 0 C (U.pivMinor q) := by
    conv_lhs => rw [← fromBlocks_toBlocks Q]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    congr 1
    · apply Matrix.ext
      intro i j
      rw [Matrix.add_apply, Matrix.mul_apply]
      change (∑ t : Fin m, U.square q (.inl i) (.inl t) * U.sol q (.inl t) j) +
        U.square q (.inl i) (.inr (.inl j)) = 0
      rw [U.sum_update_solution]
      exact U.square_mul_sol q (.inl i) j
    · apply Matrix.ext
      intro i j
      rw [Matrix.add_apply, Matrix.mul_apply]
      change (∑ t : Fin m, U.square q (.inr (.inl i)) (.inl t) * U.sol q (.inl t) j) +
        U.square q (.inr (.inl i)) (.inr (.inl j)) = U.pivMinor q i j
      rw [U.sum_update_solution]
      exact U.square_mul_sol q (.inr (.inl i)) j
  obtain ⟨u, hu⟩ := hA.isUnit
  let Ai : Matrix (Fin m) (Fin m) (Laur D) := ↑u⁻¹
  have h₁ : A * Ai = 1 := hu ▸ u.mul_inv
  have h₂ : Ai * A = 1 := hu ▸ u.inv_mul
  rw [← detOrder_submatrix_equiv (U.square q) (rowIndexEquiv m ℓ)]
  change detOrder Q = detOrder (U.pivMinor q)
  rw [← detOrder_mul_right_zero (isOrdDet_upper V) Q, hm,
    detOrder_schur_zero hA h₁ h₂ 0 C (U.pivMinor q), Matrix.mul_zero, sub_zero]

end UpdSystem

namespace Incidence

open BruhatIntervals.TypeA

/-- Evaluating the affine row square gives the determinant order of its
chosen incidence rows, also when those rows are dependent. -/
theorem rowSquare_order_eq_operator {D : Type*} [DivisionRing D] {n : ℕ}
    {a a' z : Equiv.Perm (Fin n)} (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (obs : Fin (Fintype.card (AllowedPos z)) → LowerPos n)
    (x : Fin (paramCount a z) → Laur D) (y : Fin (paramCount a' z) → Laur D) :
    detOrder (rowSquare a a' z obs x y) =
      detOrder
          ((operator a a' z (extendParams x) (extendParams y)).submatrix obs
          (allowedNumber z)) := by
  rw [rowSquare]
  dsimp only
  rw [UpdSystem.detOrder_square, pivMinor_eq_operator hz hz']

end Incidence

end Counting
