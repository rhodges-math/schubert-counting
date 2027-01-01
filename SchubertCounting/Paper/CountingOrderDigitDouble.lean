module

public import SchubertCounting.Paper.CountingRankOrdSeries
public import SchubertCounting.SkewFields.WordsGroup

/-! # Doubling the exponent of a Laurent series

Doubling is the group embedding of integer exponents that sends the central variable
to its square. Odd coefficients vanish, and even coefficients read the old series.
-/

@[expose] public section

namespace Counting

open SkewFields

variable {D : Type*} [DivisionRing D]

/-- Doubling of exponents, as a monoid endomorphism of `Multiplicative ℤ`. -/
def doubleLaurExp : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (2 * x.toAdd)
  map_one' := rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (2 * (x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd (2 * x.toAdd + 2 * y.toAdd)
    rw [mul_add]

/-- Doubling of exponents is injective. -/
theorem doubleLaurExp_injective : Function.Injective doubleLaurExp := by
  intro x y h
  have h' := congrArg Multiplicative.toAdd h
  change 2 * x.toAdd = 2 * y.toAdd at h'
  exact congrArg Multiplicative.ofAdd (show x.toAdd = y.toAdd by omega)

/-- Doubling of exponents is monotone. -/
theorem doubleLaurExp_mono : Monotone doubleLaurExp := by
  intro x y h
  have h' := Multiplicative.toAdd_le.mpr h
  exact Multiplicative.ofAdd_le.mpr (show 2 * x.toAdd ≤ 2 * y.toAdd by omega)

/-- The Laurent-series substitution sending the central variable to its square. -/
noncomputable def orderLaurDouble : Laur D →+* Laur D :=
  MNSeries.embDomainHom doubleLaurExp doubleLaurExp_injective doubleLaurExp_mono

/-- The coefficient at an even index is the old coefficient at half that index. -/
theorem orderLaurDouble_coeff_even (x : Laur D) (j : ℤ) :
    coeffL (orderLaurDouble x) (2 * j) = coeffL x j := by
  exact MNSeries.coeff_embDomain doubleLaurExp doubleLaurExp_injective doubleLaurExp_mono x
    (Multiplicative.ofAdd j)

/-- Doubling inserts zero coefficients at the odd indices. -/
theorem orderLaurDouble_coeff (x : Laur D) (j : ℤ) :
    coeffL (orderLaurDouble x) j = if j % 2 = 0 then coeffL x (j / 2) else 0 := by
  by_cases hj : j % 2 = 0
  · rw [ite_eq_left hj]
    conv_lhs => rw [show j = 2 * (j / 2) by omega]
    exact orderLaurDouble_coeff_even x (j / 2)
  · rw [ite_eq_right hj]
    apply MNSeries.coeff_embDomain_of_notMem doubleLaurExp doubleLaurExp_injective
      doubleLaurExp_mono
    rintro ⟨k, hk⟩
    have he := congrArg Multiplicative.toAdd hk
    change 2 * k.toAdd = j at he
    omega

/-- Doubling acts on a Laurent monomial by doubling its exponent. -/
theorem orderLaurDouble_piPow (j : ℤ) : orderLaurDouble (piPow j : Laur D) = piPow (2 * j) := by
  apply laur_ext
  intro i
  rw [orderLaurDouble_coeff, coeffL_piPow]
  by_cases hij : i = 2 * j
  · rw [hij, ite_eq_left (by omega), coeffL_piPow, show (2 * j) / 2 = j by omega]
    simp
  · rw [coeffL_piPow, ite_eq_right hij]
    by_cases he : i % 2 = 0
    · rw [ite_eq_left he, ite_eq_right (show i / 2 ≠ j by omega)]
    · rw [ite_eq_right he]

end Counting
