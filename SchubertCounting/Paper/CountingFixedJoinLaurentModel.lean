module

public import SchubertCounting.Paper.CountingLetterRankTwoOrder
public import Mathlib.RingTheory.HahnSeries.Valuation

/-! # Comparing the two Laurent series models for ordinary split determinants -/

@[expose] public section

namespace Counting.FixedJoin

open Finset HahnSeries Matrix SkewFields

variable {k : Type*} [Field k]

/-- A series of `Laur k` as a Laurent series in the Hahn-series model, with the same
coefficients. -/
def laurHahnSeries (x : Laur k) : LaurentSeries k where
  coeff := coeffL x
  isPWO_support' := by
    have hs := x.isPWO_support.image_of_monotoneOn (f := Multiplicative.toAdd)
      (fun _ _ _ _ h => h)
    exact hs.mono (fun i hi => ⟨Multiplicative.ofAdd i, hi, rfl⟩)

/-- The passage to the Hahn-series model of Laurent series is multiplicative. -/
theorem laurHahnSeries_mul (x y : Laur k) :
    laurHahnSeries (x * y) = laurHahnSeries x * laurHahnSeries y := by
  classical
  apply HahnSeries.ext
  funext a
  change coeffL (x * y) a = (laurHahnSeries x * laurHahnSeries y).coeff a
  rw [coeffL_mul, HahnSeries.coeff_mul]
  let s := Finset.antidiagonal (laurHahnSeries x).isPWO_support (laurHahnSeries y).isPWO_support a
  change (∑ᶠ b : ℤ, coeffL x b * coeffL y (a - b)) = ∑ gh ∈ s, coeffL x gh.1 * coeffL y gh.2
  have hs : Function.support (fun b : ℤ => coeffL x b * coeffL y (a - b)) ⊆
      (s.image Prod.fst : Set ℤ) := by
    intro b hb
    change coeffL x b * coeffL y (a - b) ≠ 0 at hb
    change b ∈ s.image Prod.fst
    refine Finset.mem_image.mpr ⟨(b, a - b), ?_, rfl⟩
    exact Finset.mem_antidiagonal.mpr
      ⟨(mul_ne_zero_iff.mp hb).1, (mul_ne_zero_iff.mp hb).2, by omega⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_antidiagonal.mp hi).2.2
    rw [show a - i.1 = i.2 by omega]
  · intro i hi j hj hij
    have hi' := (Finset.mem_antidiagonal.mp hi).2.2
    have hj' := (Finset.mem_antidiagonal.mp hj).2.2
    exact Prod.ext hij (by omega)

/-- Preserve every Laurent coefficient on passing to the commutative Hahn series model. -/
noncomputable def laurToHahn : Laur k →+* LaurentSeries k where
  toFun := laurHahnSeries
  map_zero' := HahnSeries.ext rfl
  map_one' := by
    apply HahnSeries.ext
    funext i
    change coeffL (1 : Laur k) i = (1 : LaurentSeries k).coeff i
    rw [coeffL_one, HahnSeries.coeff_one]
    split_ifs <;> rfl
  map_add' _ _ := HahnSeries.ext rfl
  map_mul' := laurHahnSeries_mul

/-- The Laurent models identify all coefficients. -/
@[simp] theorem coeff_laurToHahn (x : Laur k) (i : ℤ) :
    (laurToHahn x).coeff i = coeffL x i := rfl

/-- Central powers of the Laurent variable identify with the Hahn monomials. -/
@[simp] theorem laurToHahn_piPow (d : ℤ) :
    laurToHahn (piPow d : Laur k) = HahnSeries.single d (1 : k) := by
  apply HahnSeries.ext
  funext i
  rw [coeff_laurToHahn, coeffL_piPow, HahnSeries.coeff_single]
  by_cases hi : i = d <;> simp [hi]

/-- The two models give the same order, including at zero. -/
theorem addVal_laurToHahn (x : Laur k) : HahnSeries.addVal ℤ k (laurToHahn x) = ordL x := by
  by_cases hx : x = 0
  · rw [hx, map_zero, AddValuation.map_zero]
    simp [ordL]
  have hy : laurToHahn x ≠ 0 := by
    intro h
    exact hx (laur_ext fun j => by rw [← coeff_laurToHahn, h, HahnSeries.coeff_zero, coeffL_zero])
  rw [HahnSeries.addVal_apply_of_ne hy, ordL_of_ne hx, WithTop.coe_eq_coe]
  exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (coeffL_ordZ hx))
    (ordZ_le (HahnSeries.coeff_order_eq_zero.not.mpr hy))

/-- Passing to ordinary Hahn Laurent series identifies the determinant order with the
ordinary valued determinant. -/
theorem detOrder_laurToHahn {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m (Laur k)) :
    detOrder A = HahnSeries.addVal ℤ k (A.map laurToHahn).det := by
  let _ : CommRing (Laur k) := laurCommRing k
  rw [detOrder_eq_ordL_detL]
  change ordL A.det = HahnSeries.addVal ℤ k ((laurToHahn (k := k)).mapMatrix A).det
  rw [← RingHom.map_det, addVal_laurToHahn]

end Counting.FixedJoin
