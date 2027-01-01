module

public import SchubertCounting.Paper.CountingSquareTestRatSeries
public import SchubertCounting.Paper.CountingSquareTestSemilinear
public import SchubertCounting.Paper.CountingSquareTestCyclic
public import SchubertCounting.Paper.CountingFoldedSemilinear
public import SchubertCounting.Paper.CountingFoldedTensorBlocks

/-! # Divisibility of the kernel dimension (proof of Lemma 7.27)

Let `D` be a division ring with an endomorphism `σ` satisfying `σ^h = id` (`h = m + 1`),
extended to `D(z)` by fixing the central indeterminate `z` (`mapCoeffs σ`), and let
`J = Id_a ⊗ J_z` (`foldedRepeatHom (foldedShift z)`). If (7.29) `σ(B(z)) = J⁻¹ B(z) J`, then
`h ∣ dim ker B(z)` (`kernel_divisibility`). The determinant orders of the proof are taken for the
`z`-adic valuation, which is the order of the expansion `D(z) → D((z))`; the statement over
`D((z))` is `kernel_divisibility_laurent`.
-/

@[expose] public section

namespace Counting

open CentralMultivar Matrix SkewFields

noncomputable section

attribute [local instance] sqFracDivisionRing

variable {D : Type*} [DivisionRing D] {a m : ℕ}

private theorem sqRepeatShift_isUnit {R : Type*} [DivisionRing R] {z : R} (hz : z ≠ 0) :
    IsUnit (foldedRepeatHom (a := a) (foldedShift (m := m) z)) :=
  (sqShift_isUnit hz).map foldedRepeatHom

private theorem sqRepeatShift_pow {R : Type*} [Semiring R] (z : R) :
    (foldedRepeatHom (a := a) (foldedShift (m := m) z)) ^ (m + 1) = diagonal fun _ => z := by
  rw [← map_pow, foldedShift_pow_cycle]
  exact foldedRepeat_scalar z

/-- From `σ(B) = J⁻¹ B J` with `J` invertible to `J σ(B) = B J`. -/
theorem sqCovariant_of_conj {R : Type*} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]
    (B J Bσ : Matrix n n R) (hJ : IsUnit J) (hB : Bσ = Ring.inverse J * B * J) :
    J * Bσ = B * J := by
  rw [hB, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ hJ, one_mul]

/-- Divisibility over `D((z))`: if `σ(B) = J⁻¹ B J` with `J = Id_a ⊗ J_z`, then `h ∣ dim ker B`. -/
theorem kernel_divisibility_laurent (σ : D →+* D) (hσ : (σ^[m + 1]) = id)
    (B : Matrix (Fin a × Fin (m + 1)) (Fin a × Fin (m + 1)) (Laur D))
    (hB : B.map (mapL σ) = Ring.inverse (foldedRepeatHom (foldedShift (piPow 1))) * B *
      foldedRepeatHom (foldedShift (piPow 1))) :
    m + 1 ∣ rightNullity B := by
  let J := foldedRepeatHom (a := a) (foldedShift (m := m) (piPow 1 : Laur D))
  have hu : IsUnit J := sqRepeatShift_isUnit piPow_one_ne_zero
  have hJ : J.map (mapL σ) = J := by
    dsimp only [J]
    rw [foldedRepeat_map, foldedShift_map, mapL_piPow]
  exact foldedNullity_dvd σ B J (m + 1) (Nat.succ_pos m) hσ hJ (sqRepeatShift_pow _)
    (sqCovariant_of_conj B J _ hu hB).symm

/-- The variable `z` of `D(z)` is nonzero. -/
theorem sqVar_ne_zero : (sqVar : Frac D Unit) ≠ 0 := fun h => by
  have := congrArg sqSeries h
  rw [sqSeries_var, map_zero] at this
  exact piPow_one_ne_zero this

/-- The variable `z` is central in `D(z)`. -/
theorem sqVar_commute (x : Frac D Unit) : Commute (sqVar : Frac D Unit) x := by
  apply sqSeries_injective
  rw [map_mul, map_mul, sqSeries_var]
  exact piPow_comm 1 _

/-- Coefficient homomorphisms fix `z`. -/
theorem mapCoeffs_sqVar (σ : D →+* D) : mapCoeffs σ (sqVar : Frac D Unit) = sqVar := by
  rw [sqVar, mapCoeffs_ofPoly, AddMonoidAlgebra.mapRingHom_single, map_one]

/-- `σ^h = id` on `D` gives `σ^h = id` on `D(z)`. -/
theorem mapCoeffs_iterate (σ : D →+* D) (h : ℕ) (hσ : (σ^[h]) = id) :
    ((mapCoeffs σ : Frac D Unit →+* Frac D Unit)^[h]) = id := by
  have hL (j : ℕ) (x : Frac D Unit) :
      sqSeries ((mapCoeffs σ)^[j] x) = (mapL σ)^[j] (sqSeries x) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, sqSeries_mapCoeffs]
  have hC (j : ℕ) (y : Laur D) (d : ℤ) : coeffL ((mapL σ)^[j] y) d = (σ^[j]) (coeffL y d) := by
    induction j generalizing y with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, coeffL_mapL]
  funext x
  apply sqSeries_injective
  rw [hL]
  exact laur_ext fun d => by rw [hC, hσ]; rfl

/-- **Divisibility of the kernel dimension.** Let `σ` satisfy `σ^h = id` on `D`, extended to `D(z)`
by fixing `z`, and let `J = Id_a ⊗ J_z`. If `B(z)` over `D(z)` satisfies (7.29)
`σ(B(z)) = J⁻¹ B(z) J`, then `h ∣ dim_{D(z)} ker B(z)`. -/
theorem kernel_divisibility (σ : D →+* D) (hσ : (σ^[m + 1]) = id)
    (B : Matrix (Fin a × Fin (m + 1)) (Fin a × Fin (m + 1)) (Frac D Unit))
    (hB : B.map (mapCoeffs σ) = Ring.inverse (foldedRepeatHom (foldedShift sqVar)) * B *
      foldedRepeatHom (foldedShift sqVar)) :
    m + 1 ∣ rightNullity B := by
  let J := foldedRepeatHom (a := a) (foldedShift (m := m) (sqVar : Frac D Unit))
  have hu : IsUnit J := sqRepeatShift_isUnit sqVar_ne_zero
  have hc := sqCovariant_of_conj B J _ hu hB
  let J' := foldedRepeatHom (a := a) (foldedShift (m := m) (piPow 1 : Laur D))
  have hJ' : J.map sqSeries = J' := by
    dsimp only [J, J']
    rw [foldedRepeat_map, foldedShift_map, sqSeries_var]
  have hm : (B.map (mapCoeffs σ)).map sqSeries = (B.map sqSeries).map (mapL σ) := by
    rw [Matrix.map_map, Matrix.map_map]
    congr 1
    funext x
    exact sqSeries_mapCoeffs σ x
  have hc' : J' * (B.map sqSeries).map (mapL σ) = B.map sqSeries * J' := by
    have h := congrArg sqSeries.mapMatrix hc
    rw [map_mul, map_mul] at h
    change J.map sqSeries * (B.map (mapCoeffs σ)).map sqSeries = B.map sqSeries * J.map sqSeries
      at h
    rwa [hJ', hm] at h
  have hJ'u : IsUnit J' := sqRepeatShift_isUnit piPow_one_ne_zero
  have hB' : (B.map sqSeries).map (mapL σ) =
      Ring.inverse J' * B.map sqSeries * J' := by
    rw [mul_assoc, ← hc', ← mul_assoc, Ring.inverse_mul_cancel _ hJ'u, one_mul]
  rw [← sqSeries_rightNullity]
  exact kernel_divisibility_laurent σ hσ _ hB'

end

end Counting
