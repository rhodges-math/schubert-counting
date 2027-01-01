module

public import SchubertCounting.Paper.CountingFoldedConjugate

/-! # Affine wrap substitution and its Frobenius covariance -/

@[expose] public section

namespace Counting

open Matrix Fin.NatCast

variable {K L R : Type*} [Field K] [Field L] [Algebra K L] [Semiring R] {m : ℕ}

/-- The entries of a wrapped cyclic matrix, mapped to the coefficient ring. -/
def foldedWrapped (σ : L ≃ₐ[K] L) (c : Fin (m + 1) → L) (φ : L →+* R) (z : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun p q => φ (cycV1 σ c p q) * (if p < q then z else 1)

/-- The wrapped cyclic matrix is affine in its central wrap. -/
theorem foldedWrapped_affine (σ : L ≃ₐ[K] L) (c : Fin (m + 1) → L) (φ : L →+* R)
    (z : R) (hz : ∀ x, Commute z x) :
    foldedWrapped σ c φ z = (cycVlow σ c).map φ + z • (cycVup σ c).map φ := by
  refine Matrix.ext fun p q => ?_
  by_cases he : p < q
  · simp only [foldedWrapped, cycV1, cycVlow, cycVup, he, ite_true, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_zero, zero_add]
    exact (hz _).symm.eq
  · simp [foldedWrapped, cycV1, cycVlow, cycVup, he]

private theorem foldedWrap_flags (z : R) (p q : Fin (m + 1)) :
    (if p = 0 then z else 1) * (if p - 1 < q then z else 1) =
      (if p < q + 1 then z else 1) * (if q = Fin.last m then z else 1) := by
  have h1 : p - 1 < q ↔ p ≠ 0 ∧ p.val ≤ q.val := by
    rw [Fin.lt_def, Fin.coe_sub_one]
    have hq := q.isLt
    by_cases hp : p = 0
    · simp only [hp, ite_true, ne_eq, not_true_eq_false, false_and, iff_false]
      omega
    · simp only [hp, ite_false, ne_eq, not_false_eq_true, true_and]
      have hpos : p.val ≠ 0 := fun he => hp (Fin.ext he)
      omega
  have h2 : p < q + 1 ↔ q ≠ Fin.last m ∧ p.val ≤ q.val := by
    rw [Fin.lt_def, Fin.val_add_one]
    by_cases hq : q = Fin.last m
    · simp [hq]
    · simp only [hq, ite_false, ne_eq, not_false_eq_true, true_and]
      omega
  simp only [h1, h2]
  by_cases hp : p = 0 <;> by_cases hq : q = Fin.last m
  · simp [hp, hq]
  · simp [hp, hq]
  · subst q
    have hm : p.val ≤ m := Nat.lt_succ_iff.mp p.isLt
    simp [hp, hm]
  · by_cases hpq : p.val ≤ q.val <;> simp [hp, hq, hpq]

/-- Frobenius takes the wrapped matrix to a conjugate of the matrix at the next wrap. -/
theorem foldedWrapped_covariance (σ : L ≃ₐ[K] L) (hσ : σ ^ (m + 1) = 1)
    (c : Fin (m + 1) → L) (φ : L →+* R) (ρ : R →+* R)
    (hφ : ∀ x, ρ (φ x) = φ (σ x)) (z : R) (hz : ∀ x, Commute (ρ z) x) :
    foldedWrapped σ c φ (ρ z) * foldedShift (ρ z) =
      foldedShift (ρ z) * (foldedWrapped σ c φ z).map ρ := by
  refine Matrix.ext fun p q => ?_
  rw [mul_foldedShift_apply, foldedShift_mul_apply, Matrix.map_apply]
  simp only [foldedWrapped, cycV1, map_mul, apply_ite ρ, map_one]
  have hIndex : p - (q + 1) = p - 1 - q := by rw [sub_add_eq_sub_sub, sub_right_comm]
  rw [hIndex, ← foldedCyclicPower_succ σ hσ q, AlgEquiv.mul_apply, ← hφ,
    mul_assoc, ← foldedWrap_flags, ← mul_assoc]
  have hComm (x : R) : Commute (if p = 0 then ρ z else 1) x := by
    split_ifs
    · exact hz _
    · exact Commute.one_left _
  rw [← (hComm _).eq, mul_assoc]

end Counting
