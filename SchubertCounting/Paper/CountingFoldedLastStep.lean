module

public import SchubertCounting.FPFields.KummerMath
public import Mathlib.FieldTheory.Finite.Extension

/-! # A generator in the last quadratic step has a full Frobenius orbit -/

@[expose] public section

namespace Counting

open Module
open scoped Function

variable {K P L : Type*} [Field K] [Field P] [Field L]
variable [Fintype K] [Fintype P] [Finite L] [Algebra K P] [Algebra P L] [Algebra K L]
variable [IsScalarTower K P L]

omit [Fintype P] [Finite L] in
/-- In degree two there is an element outside the preceding field. -/
theorem exists_foldedQuadratic_generator (hL : finrank P L = 2) :
    ∃ x : L, x ∉ Set.range (algebraMap P L) := by
  by_contra! h
  have hSurj : Function.Surjective (algebraMap P L) := fun x => h x
  have hDeg : finrank P L = 1 := (Algebra.finrank_eq_one_iff_bijective_algebraMap).mpr
    ⟨(algebraMap P L).injective, hSurj⟩
  omega

/-- An element outside the penultimate field of a quadratic tower has the full orbit. -/
theorem foldedQuadratic_orbit (k : ℕ) (hP : finrank K P = 2 ^ k) (hL : finrank P L = 2)
    (α : L) (hα : α ∉ Set.range (algebraMap P L)) :
    Function.Injective (fun i : Fin (2 ^ (k + 1)) =>
      ((FiniteField.frobeniusAlgEquivOfAlgebraic K L) ^ i.val) α) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  let p := Function.minimalPeriod (σ : L → L) α
  have hDim : finrank K L = 2 ^ (k + 1) := by
    rw [← Module.finrank_mul_finrank K P L, hL, hP, pow_succ]
  have hOrd : orderOf σ = 2 ^ (k + 1) :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K L).trans hDim
  have hPow : σ ^ (2 ^ (k + 1) : ℕ) = 1 := hOrd ▸ pow_orderOf_eq_one σ
  have hPeriod : Function.IsPeriodicPt (σ : L → L) (2 ^ (k + 1)) α := by
    change (σ^[2 ^ (k + 1)]) α = α
    rw [← AlgEquiv.coe_pow, hPow, AlgEquiv.one_apply]
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hPeriod.minimalPeriod_dvd
  have hjfull : j = k + 1 := by
    by_contra hjne
    have hjk : j ≤ k := by omega
    have hd : p ∣ 2 ^ k := by
      change Function.minimalPeriod (σ : L → L) α ∣ 2 ^ k
      rw [he]
      exact pow_dvd_pow (2 : ℕ) hjk
    have hf := Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hd
    change (σ^[2 ^ k]) α = α at hf
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ← hP,
      ← Module.card_eq_pow_finrank] at hf
    exact hα (FPFields.exists_algebraMap_of_pow_card hf)
  have hp : p = 2 ^ (k + 1) := he.trans (congrArg (fun j : ℕ => 2 ^ j) hjfull)
  intro i j hij
  apply Fin.ext
  have hi : i.val ∈ Set.Iio p := by rw [Set.mem_Iio, hp]; exact i.isLt
  have hj : j.val ∈ Set.Iio p := by rw [Set.mem_Iio, hp]; exact j.isLt
  apply Function.iterate_injOn_Iio_minimalPeriod hi hj
  simpa only [AlgEquiv.coe_pow] using hij

end Counting
