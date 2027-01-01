module

public import SchubertCounting.Paper.CountingBlockTail
public import SchubertCounting.SchubertIntersections.PolynomialCoefficients

/-! # Schubert coefficients of repeated permutation blocks -/

@[expose] public section

namespace Counting

open FinitaryPerm MvPolynomial SchubertIntersections SchubertPolynomial

private theorem divided_schubert_zero_on_suffix {m : ℕ} {u : FinitaryPerm ℕ+}
    (hu : IsSupported m u) (i : ℕ+) :
    dividedDifference ℤ (blockPosition m i) (schubert ℤ u) = 0 := by
  have h₀ := lt_blockPosition m i
  have h₁ : m < (blockPosition m i + 1 : ℕ+).val := by
    change m < (blockPosition m i).val + 1
    omega
  apply divided_schubert_of_ascent
  rw [hu _ h₀, hu _ h₁]
  exact Nat.lt_succ_self _

private theorem wordDivided_mul_prefix {m : ℕ} {u v : FinitaryPerm ℕ+}
    (hu : IsSupported m u) (hv : IsSupported m v)
    (word : List ℕ+) (p : MvPolynomial ℕ+ ℤ) :
    wordDividedDifference ℤ (word.map (blockPosition m)) ((schubert ℤ u * schubert ℤ v) * p) =
      (schubert ℤ u * schubert ℤ v) * wordDividedDifference ℤ (word.map (blockPosition m)) p := by
  induction word with
  | nil => simp
  | cons i word ih =>
    simp only [List.map_cons, wordDividedDifference_cons, LinearMap.comp_apply, ih]
    let j := blockPosition m i
    have hdu : dividedDifference ℤ j (schubert ℤ u) = 0 := divided_schubert_zero_on_suffix hu i
    have hdv : dividedDifference ℤ j (schubert ℤ v) = 0 := divided_schubert_zero_on_suffix hv i
    have hj : j ≠ j + 1 := (show j < j + 1 from Nat.lt_succ_self j.val).ne
    have hsu := (variableDividedDifference_eq_zero hj (schubert ℤ u)).mp hdu
    have hsv := (variableDividedDifference_eq_zero hj (schubert ℤ v)).mp hdv
    change dividedDifference ℤ j ((schubert ℤ u * schubert ℤ v) * _) = _
    rw [dividedDifference_mul, dividedDifference_mul, hdu, hdv, map_mul, hsu, hsv,
      zero_mul, mul_zero, zero_add, zero_mul, zero_add]

private theorem permutationDivided_mul_prefix {m : ℕ} {u v : FinitaryPerm ℕ+}
    (hu : IsSupported m u) (hv : IsSupported m v)
    (w : FinitaryPerm ℕ+) (p : MvPolynomial ℕ+ ℤ) :
    permutationDividedDifference ℤ (shiftBlockPerm m w) ((schubert ℤ u * schubert ℤ v) * p) =
      (schubert ℤ u * schubert ℤ v) * permutationDividedDifference ℤ (shiftBlockPerm m w) p := by
  have hr := (isReducedWordIn_lexFirst w).1
  have hS : IsReducedWord (shiftBlockPerm m w) (w.lexFirstReducedWord.map (blockPosition m)) := by
    constructor
    · rw [← shiftBlockPerm_word, hr.1]
    · rw [List.length_map, hr.2, shiftBlockPerm_length]
  rw [permutationDividedDifference_eq _ hS]
  exact wordDivided_mul_prefix hu hv _ p

private theorem homogeneous_zero_eq_C {p : MvPolynomial ℕ+ ℤ} (h : p.IsHomogeneous 0) :
    p = C (p.coeff 0) := by
  classical
  ext e
  by_cases he : e = 0
  · subst e
    exact (MvPolynomial.constantCoeff_C ℕ+ (p.coeff 0)).symm
  · rw [coeff_C_of_ne_zero he]
    exact h.coeff_eq_zero (fun hv => he ((Finsupp.degree_eq_zero_iff e).mp hv))

/-- Extracting the Schubert coefficient in two disjoint blocks multiplies their
coefficients, when the degree of the output on the second block is balanced. -/
theorem structureConst_blockSum {m : ℕ} {u v w : FinitaryPerm ℕ+}
    (hu : IsSupported m u) (hv : IsSupported m v) (hw : IsSupported m w)
    (U V W : FinitaryPerm ℕ+) (hbal : W.length = U.length + V.length) :
    structureConst (u * shiftBlockPerm m U) (v * shiftBlockPerm m V) (w * shiftBlockPerm m W) =
      structureConst u v w * structureConst U V W := by
  let U' := shiftBlockPerm m U
  let V' := shiftBlockPerm m V
  let W' := shiftBlockPerm m W
  have hlen : (w * W').length = w.length + W'.length := by
    simpa only [W', shiftBlockPerm_length] using length_mul_shiftBlockPerm hw W
  have hdeg : W'.length = U'.length + V'.length := by
    simpa only [U', V', W', shiftBlockPerm_length] using hbal
  have hHom := permutationDivided_isHomogeneous W'
    ((schubert_isHomogeneous (R := ℤ) U').mul (schubert_isHomogeneous (R := ℤ) V'))
  rw [← hdeg, Nat.sub_self] at hHom
  have hC : permutationDividedDifference ℤ W' (schubert ℤ U' * schubert ℤ V') =
      C (structureConst U V W) := by
    rw [homogeneous_zero_eq_C hHom, ← schubertFunctional_apply, ← structureConst_eq_functional]
    exact congrArg C (structureConst_shiftBlockPerm m U V W)
  change structureConst (u * U') (v * V') (w * W') = _
  rw [structureConst_eq_functional, schubertFunctional_apply,
    schubert_mul_of_disjoint_intervals ℤ m u U' hu (fun j hj => shiftBlockPerm_below m U hj),
    schubert_mul_of_disjoint_intervals ℤ m v V' hv (fun j hj => shiftBlockPerm_below m V hj),
    permutationDividedDifference_mul _ _ hlen, LinearMap.comp_apply,
    mul_mul_mul_comm, permutationDivided_mul_prefix hu hv W, hC]
  rw [mul_comm _ (C (structureConst U V W)), C_mul', map_smul, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul,
    ← schubertFunctional_apply, ← structureConst_eq_functional, mul_comm]

/-- For consecutive finite blocks, Schubert coefficients multiply under block
sum if the second block has its balanced degree. -/
theorem schubertCoefficient_blockSum {m n : ℕ}
    (u v w : Equiv.Perm (Fin m)) (U V W : Equiv.Perm (Fin n))
    (hbal : finiteLength W = finiteLength U + finiteLength V) :
    schubertCoefficient (blockSumPerm u U) (blockSumPerm v V) (blockSumPerm w W) =
      schubertCoefficient u v w * schubertCoefficient U V W := by
  have h : (schubertCoefficient (blockSumPerm u U) (blockSumPerm v V) (blockSumPerm w W) : ℤ) =
      (schubertCoefficient u v w : ℤ) * (schubertCoefficient U V W : ℤ) := by
    simp only [schubertCoefficient_eq_structureConst, ofFinite_blockSumPerm]
    apply structureConst_blockSum (isSupported_ofFinite m u) (isSupported_ofFinite m v)
      (isSupported_ofFinite m w)
    simpa only [length_ofFinite] using hbal
  exact_mod_cast h

/-- Repeat a permutation on consecutive blocks of the same size. -/
def repeatBlockPerm {n : ℕ} (u : Equiv.Perm (Fin n)) : (k : ℕ) → Equiv.Perm (Fin (k * n))
  | 0 => 1
  | k + 1 => (finCongr (Nat.succ_mul k n).symm).permCongr (blockSumPerm (repeatBlockPerm u k) u)

private theorem schubertCoefficient_finCongr {m n : ℕ} (h : m = n)
    (u v w : Equiv.Perm (Fin m)) :
    schubertCoefficient ((finCongr h).permCongr u) ((finCongr h).permCongr v)
      ((finCongr h).permCongr w) = schubertCoefficient u v w := by
  subst n
  rfl

/-- Repeating a balanced Schubert problem on consecutive blocks raises its
coefficient to the number of copies. -/
theorem schubertCoefficient_repeatBlockPerm {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbal : finiteLength w = finiteLength u + finiteLength v) (k : ℕ) :
    schubertCoefficient (repeatBlockPerm u k) (repeatBlockPerm v k) (repeatBlockPerm w k) =
      (schubertCoefficient u v w) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, ← schubertCoefficient_finCongr (Nat.zero_mul n)]
    exact schubertCoefficient_rank_zero _ _ _
  | succ k ih =>
    simp only [repeatBlockPerm, schubertCoefficient_finCongr,
      schubertCoefficient_blockSum _ _ _ u v w hbal, ih, pow_succ]

end Counting
