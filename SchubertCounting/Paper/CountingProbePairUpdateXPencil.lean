module

public import SchubertCounting.Paper.CountingProbePairUpdateScale
public import SchubertCounting.Paper.CountingProbePairUpdateSplit

/-! # The pencils of the update of the first list (proof of Proposition 8.35)

For the exponents of `𝖷`, Proposition 8.35 fixes `S_Y` in (8.28): this gives the pencil
`A_α(·, S_Y)` of size `qt` in the `m_F` variables of `𝖷` (`fixedYPencil`), whose evaluation at a
tuple `T` is `A_α(T, S_Y)` with the coordinates regrouped (`tensMat_fixedY`). Over the division
algebra `E` the text uses the pencil `M` of (8.30), whose evaluation at `T` is the evaluation
at `𝖸` of the pencil `A_α(T, ·)` over `K(π)` (`evalLetters_fixedX`).

* `swapIndex`: the regrouping `((r, u), x) ↦ ((r, x), u)`.
* `tensMat_fixedY`: `A_α(·, S_Y)` at `T` is `A_α(T, ·)` at `S_Y`, regrouped.
* `pqBlock_pairPencil_x`: the `(r, c)` block of `A_α(S_X, S_Y)⁻¹` is the array `xArray` of the
  inverse of `A_α(·, S_Y)` at `S_X`, in rows `(r, u)` and columns `(c, v)`.
* `bitPencil_fixedY`, `bitPencil_firstList`: (8.3) applied to `π^d A_α(·, S_Y)` and to `π^d M`
  with the bits of the first list gives `π^{d+ε_0} A_{α'}(·, S_Y)` and `π^{d+ε_0} M_{α'}`.
* `evalLetters_fixedX`: `M(T)` is `A_α(T, ·)` evaluated at `𝖸`.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

noncomputable section

variable {K : Type} [Field K] {mF mG t p q n : ℕ}

/-- **The coefficients of `A_α(·, S_Y)`**: (8.28) with `S_Y` fixed, as a pencil in the `m_F`
variables of `𝖷` on the coordinates `(r, u)`. -/
def fixedYCoeffs (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    Option (Fin mF) → Matrix (Fin t × Fin q) (Fin t × Fin q) (Laur K) :=
  passiveXCoeffs (fun l => OrderPrice.valuedCoefficients C α (l.map Sum.swap)) (optLetter SY)

/-- **The pencil `A_α(·, S_Y)`** of size `tq` in the `m_F` variables of `𝖷`. -/
def fixedYPencil (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    Option (Fin mF) → Matrix (Fin (t * q)) (Fin (t * q)) (Laur K) :=
  fun l => (fixedYCoeffs C α SY l).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

private theorem algebraMap_laur (z : K) : algebraMap K (Laur K) z = MNSeries.C z := rfl

/-- **The regrouping** `((r, u), x) ↦ ((r, x), u)` of the coordinates. -/
def swapIndex (t q n : ℕ) : Fin (t * q) × Fin n ≃ Fin (t * n) × Fin q where
  toFun x := (finProdFinEquiv ((finProdFinEquiv.symm x.1).1, x.2), (finProdFinEquiv.symm x.1).2)
  invFun y := (finProdFinEquiv ((finProdFinEquiv.symm y.1).1, y.2), (finProdFinEquiv.symm y.1).2)
  left_inv x := by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv y := by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- **`A_α(·, S_Y)` at `T` is `A_α(T, ·)` at `S_Y`**, regrouped: both are
`A_0 ⊗ Id ⊗ Id + ∑_i π^{α_i} A_i ⊗ T_i ⊗ Id + ∑_j π^{α_{m_F+j}} A_{m_F+j} ⊗ Id ⊗ S_{Y,j}`. -/
theorem tensMat_fixedY (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SY : Fin mG → Matrix (Fin q) (Fin q) K)
    (T : Fin mF → Matrix (Fin n) (Fin n) K) :
    tensMat (fixedYPencil C α SY) (optLetter T) =
      (tensMat (fixedXPencil C α T) (optLetter SY)).submatrix (swapIndex t q n)
        (swapIndex t q n) := by
  refine Matrix.ext fun ⟨x₁, k⟩ ⟨y₁, k'⟩ => ?_
  obtain ⟨⟨a, u⟩, rfl⟩ := finProdFinEquiv.surjective x₁
  obtain ⟨⟨a', u'⟩, rfl⟩ := finProdFinEquiv.surjective y₁
  simp only [tensMat, fixedYPencil, fixedXPencil, fixedYCoeffs, fixedXCoeffs, submatrix_apply,
    swapIndex, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Fintype.sum_option, passiveXCoeffs,
    Matrix.of_apply, Option.map_none, Option.map_some, Sum.swap_inl, Sum.swap_inr, optLetter,
    Option.elim, algebraMap_laur]
  by_cases hu : u = u' <;> by_cases hk : k = k' <;> simp [hu, hk, Matrix.one_apply]
  abel

/-- **The `(r, c)` block of `A_α(S_X, S_Y)⁻¹`** is the array of the inverse of `A_α(·, S_Y)` at
`S_X`, in the rows `(r, u)` and columns `(c, v)`. -/
theorem pqBlock_pairPencil_x (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SX : Fin mF → Matrix (Fin p) (Fin p) K)
    (SY : Fin mG → Matrix (Fin q) (Fin q) K) (r c : Fin t) :
    pqBlock (Ring.inverse (pairPencil C α SX SY)) r c =
      xArray (Ring.inverse (tensMat (fixedYPencil C α SY) (optLetter SX)))
        (fun u => finProdFinEquiv (r, u)) (fun v => finProdFinEquiv (c, v)) := by
  unfold pairPencil
  rw [inverse_submatrix_equiv, tensMat_fixedY, inverse_submatrix_equiv]
  refine Matrix.ext fun x y => ?_
  simp only [pqBlock, xArray, swapIndex, pairIndex, submatrix_apply, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]

/-- `A_α(·, S_Y)` at `T` is invertible iff `A_α(T, ·)` at `S_Y` is. -/
theorem isUnit_fixedY_iff (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (SY : Fin mG → Matrix (Fin q) (Fin q) K)
    (T : Fin mF → Matrix (Fin n) (Fin n) K) :
    IsUnit (tensMat (fixedYPencil C α SY) (optLetter T)) ↔
      IsUnit (tensMat (fixedXPencil C α T) (optLetter SY)) := by
  rw [tensMat_fixedY, isUnit_submatrix_iff]

private theorem piPow_mul_C' (u v : ℤ) (c : Laur K) :
    piPow u * (c * piPow v) = c * piPow (u + v) := by
  rw [← mul_assoc, piPow_comm, mul_assoc, piPow_mul]

/-- **(8.3) for the first list applied to `π^d A_α(·, S_Y)`**: if `α'` agrees with `α` on the
second list and `α'_i + ε_0 = α_i + ε_i` on the first, the bit change gives
`π^{d+ε_0} A_{α'}(·, S_Y)`. -/
theorem bitPencil_fixedY (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α α' : Fin mF ⊕ Fin mG → ℤ) (SY : Fin mG → Matrix (Fin q) (Fin q) K) (d : ℤ)
    (ε : Option (Fin mF) → Bool) (hY : ∀ j, α' (.inr j) = α (.inr j))
    (hX : ∀ i, α' (.inl i) + (ε none).toNat = α (.inl i) + (ε (some i)).toNat) :
    bitPencil ε (fun l => piScale d (fixedYPencil C α SY l)) =
      fun l => piScale (d + (ε none).toNat) (fixedYPencil C α' SY l) := by
  funext l
  cases l with
  | none =>
    have hv : ∀ l' : Option (Fin mG), OrderPrice.valuedCoefficients C α
        ((l'.map Sum.inl).map Sum.swap) =
        OrderPrice.valuedCoefficients C α' ((l'.map Sum.inl).map Sum.swap) := fun l' => by
      cases l' with
      | none => rfl
      | some j => simp [OrderPrice.valuedCoefficients, hY]
    have he : fixedYPencil C α SY none = fixedYPencil C α' SY none := by
      simp only [fixedYPencil, fixedYCoeffs, passiveXCoeffs, hv]
    rw [bitPencil, piScale_piScale_add, he, add_comm]
  | some i =>
    refine Matrix.ext fun x y => ?_
    simp only [bitPencil, piScale, fixedYPencil, fixedYCoeffs, passiveXCoeffs,
      OrderPrice.valuedCoefficients, Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Option.map_some, Sum.swap_inr, Option.elim]
    split_ifs
    · simp only [piPow_mul_C']
      congr 2
      have := hX i
      omega
    · simp

/-- **(8.3) for the first list applied to `π^d M`** over `E(π)`: with the same `α'`, the bit
change gives `π^{d+ε_0} M_{α'}`. -/
theorem bitPencil_firstList {E : Type} [DivisionRing E] [Algebra K E]
    (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K) (α α' : Fin mF ⊕ Fin mG → ℤ)
    (Y : Fin mG → E) (d : ℤ) (ε : Option (Fin mF) → Bool) (hY : ∀ j, α' (.inr j) = α (.inr j))
    (hX : ∀ i, α' (.inl i) + (ε none).toNat = α (.inl i) + (ε (some i)).toNat) :
    bitPencil ε (fun l => piScale d (firstListPencil C α Y l)) =
      fun l => piScale (d + (ε none).toNat) (firstListPencil C α' Y l) := by
  funext l
  cases l with
  | none =>
    have hv : ∀ l' : Option (Fin mG), OrderPrice.valuedCoefficients C α (l'.map Sum.inr) =
        OrderPrice.valuedCoefficients C α' (l'.map Sum.inr) := fun l' => by
      cases l' with
      | none => rfl
      | some j => simp [OrderPrice.valuedCoefficients, hY]
    have he : firstListPencil C α Y none = firstListPencil C α' Y none := by
      simp only [firstListPencil, activeXCoeffs, hv]
    rw [bitPencil, piScale_piScale_add, he, add_comm]
  | some i =>
    refine Matrix.ext fun x y => ?_
    simp only [bitPencil, piScale, firstListPencil, activeXCoeffs,
      OrderPrice.valuedCoefficients, Matrix.of_apply, Matrix.map_apply, Option.elim, map_mul,
      mapL_piPow, mapL_C]
    rw [← mul_assoc, ← mul_assoc, piPow_mul, piPow_comm, piPow_comm (d + _), mul_assoc,
      mul_assoc, piPow_mul, piPow_mul]
    congr 2
    have := hX i
    omega

section Letters

variable {E : Type} [DivisionRing E] [Algebra K E]

/-- Scaling every coefficient by `π^j` scales the evaluation at letters in `E`. -/
theorem evalLetters_piScale {a : ℕ} (Y : Fin mG → E) (j : ℤ)
    (N : Option (Fin mG) → Matrix (Fin a) (Fin a) (Laur K)) :
    evalLetters Y (fun l => piScale j (N l)) = piScale j (evalLetters Y N) := by
  refine Matrix.ext fun x y => ?_
  simp only [evalLetters, piScale, Matrix.of_apply, map_mul, mapL_piPow, Finset.mul_sum,
    mul_assoc]

/-- Scaling every coefficient by `π^j` scales the evaluation at a tuple over `K`. -/
theorem tensMat_piScale_E {a : ℕ} (j : ℤ) (M : Option (Fin mF) → Matrix (Fin a) (Fin a) (Laur E))
    (T : Fin mF → Matrix (Fin n) (Fin n) K) :
    tensMat (fun l => piScale j (M l)) (optLetter T) = piScale j (tensMat M (optLetter T)) := by
  refine Matrix.ext fun x y => ?_
  simp only [tensMat, piScale, Matrix.of_apply, Finset.mul_sum, mul_assoc]

/-- **`M(T)` is `A_α(T, ·)` evaluated at `𝖸`** (by (8.30)), with the coordinates of `Fin (tn)`
regrouped as `(r, x)`. -/
theorem evalLetters_fixedX (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (Y : Fin mG → E) (T : Fin mF → Matrix (Fin n) (Fin n) K) :
    evalLetters Y (fixedXPencil C α T) = (tensMat (firstListPencil C α Y) (optLetter T)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [firstListPencil, ← evalDivisionPencil_passiveXCoeffs _ (optLetter T) rfl Y]
  refine Matrix.ext fun x y => ?_
  simp only [evalLetters, evalDivisionPencil, fixedXPencil, fixedXCoeffs, submatrix_apply,
    Fintype.sum_option, optLetter, Option.elim, map_one, mul_one]

/-- The same for the scaled pencils `π^j A_α(T, ·)` and `π^j M`. -/
theorem evalLetters_fixedX_piScale (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (α : Fin mF ⊕ Fin mG → ℤ) (Y : Fin mG → E) (T : Fin mF → Matrix (Fin n) (Fin n) K) (j : ℤ) :
    evalLetters Y (fun l => piScale j (fixedXPencil C α T l)) =
      (tensMat (fun l => piScale j (firstListPencil C α Y l)) (optLetter T)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [evalLetters_piScale, evalLetters_fixedX, tensMat_piScale_E]
  rfl

end Letters

end

end Counting.ProbePair
