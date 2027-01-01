module

public import SchubertCounting.Paper.CountingProbePairUpdateStep

/-! # Coefficients of the data of (8.24) and (8.25) (Proposition 8.35)

The coefficient matrices over `K` used by the step are the coefficients of the matrices over
`K((π))` in Propositions 8.23 and 8.35:

* `laurCoeffMat_piScale_nat`: coefficient `t` of `π^b X` is coefficient `t - b` of `X` for
  integral `X` (and zero for `t < b`);
* `laurCoeffMat_rectTensor_bit`: the coefficients of `∑_l π^{ε_l} X_l ⊗ S_l` (the coefficient
  matrix of (8.24)) are `∑_l (π^{ε_l} X_l)_t ⊗ S_l` (`bitShift`);
* `laurCoeffMat_probeRead`: the readback (8.17) commutes with taking coefficients.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

variable {K : Type} [Field K] {ι κ β : Type*}

/-- `π^b X` is integral for integral `X` and `b ≥ 0`. -/
theorem isIntMat_piScale_nat (b : ℕ) {X : Matrix ι κ (Laur K)} (hX : IsIntMat X) :
    IsIntMat (piScale (b : ℤ) X) :=
  fun i j => isIntL_mul (isIntL_piPow (Int.natCast_nonneg _)) (hX i j)

/-- **Coefficients of `π^b X`** for integral `X`. -/
theorem laurCoeffMat_piScale_nat (b : ℕ) {X : Matrix ι κ (Laur K)} (hX : IsIntMat X) (t : ℕ) :
    laurCoeffMat (piScale (b : ℤ) X) t = if b ≤ t then laurCoeffMat X ((t - b : ℕ) : ℤ) else 0 :=
  by
  refine Matrix.ext fun i j => ?_
  change coeffL (piPow (b : ℤ) * X i j) t = _
  rw [coeffL_piPow_mul]
  by_cases hb : b ≤ t
  · rw [ite_eq_left hb, Nat.cast_sub hb]
    rfl
  · rw [ite_eq_right hb, hX i j _ (by omega)]
    rfl

/-- The constant of a matrix entry over `K` in `K((π))`. -/
private theorem coeffL_mul_algebraMap (z : Laur K) (c : K) (t : ℤ) :
    coeffL (z * algebraMap K (Laur K) c) t = coeffL z t * c :=
  coeffL_mul_C z c t

variable [Fintype β] [DecidableEq β]

/-- **Coefficients of the coefficient matrix of (8.24)**: coefficient `t` of
`∑_l π^{ε_l} X_l ⊗ S_l` is `∑_l (π^{ε_l} X_l)_t ⊗ S_l` for integral `X_l`. -/
theorem laurCoeffMat_rectTensor_bit {m : ℕ} (ε : Option (Fin m) → Bool)
    (X : Option (Fin m) → Matrix ι κ (Laur K)) (hX : ∀ l, IsIntMat (X l))
    (S : Fin m → Matrix β β K) (t : ℕ) :
    laurCoeffMat (rectTensor (fun l => piScale ((ε l).toNat : ℤ) (X l)) (optLetter S)) t =
      rectTensor (fun l => bitShift (ε l) (fun t => laurCoeffMat (X l) t) t) (optLetter S) := by
  refine Matrix.ext fun x y => ?_
  simp only [laurCoeffMat, Matrix.map_apply, rectTensor, Matrix.of_apply, coeffL_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [piScale, Matrix.of_apply]
  rw [coeffL_mul_algebraMap, coeffL_piPow_mul, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  unfold bitShift
  by_cases hb : (ε l).toNat ≤ t
  · rw [ite_eq_left hb]
    change _ = coeffL (X l x.1 y.1) ((t - (ε l).toNat : ℕ) : ℤ)
    rw [Nat.cast_sub hb]
  · rw [ite_eq_right hb, hX l x.1 y.1 _ (by omega)]
    rfl

variable {m n : ℕ}

private theorem single_mul_apply {R : Type*} [Ring R] (e : Fin n) (B : Matrix (Fin n) (Fin n) R)
    (x y : Fin n) : (Matrix.single e e (1 : R) * B) x y = if x = e then B e y else 0 := by
  by_cases h : x = e
  · subst h
    simp [Matrix.mul_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, h, Ne.symm h]

/-- **The readback (8.17) commutes with coefficients.** -/
theorem laurCoeffMat_probeRead (e : Fin n)
    (F : Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) (Laur K)) (l : Option (Fin m))
    (t : ℤ) : laurCoeffMat (probeRead e F l) t = probeReadK e (laurCoeffMat F t) l := by
  refine Matrix.ext fun x y => ?_
  cases l with
  | none =>
    simp only [laurCoeffMat, Matrix.map_apply, probeRead, probeReadK, contractedCoeffs,
      Matrix.add_apply]
    rw [coeffL_add, single_mul_apply, single_mul_apply]
    by_cases h : x = e
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, coeffL_zero]
      rfl
  | some i =>
    simp only [laurCoeffMat, Matrix.map_apply, probeRead, probeReadK, contractedCoeffs,
      Matrix.neg_apply, coeffL_neg]
    rfl

end Counting.ProbePair
