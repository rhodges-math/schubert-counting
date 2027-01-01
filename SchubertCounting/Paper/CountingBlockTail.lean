module

public import SchubertCounting.Paper.CountingBlockPerm
public import SchubertCounting.SchubertPolynomials.Products.Constants

/-! # Removing the fixed prefix in Schubert coefficient extraction -/

@[expose] public section

namespace Counting

open FinitaryPerm MvPolynomial SchubertPolynomial

variable (R : Type*) [CommRing R]

/-- Set the initial variables to zero and renumber the suffix variables. -/
noncomputable def dropBlockVariables (m : ℕ) : MvPolynomial ℕ+ R →ₐ[R] MvPolynomial ℕ+ R :=
  aeval (fun j => if hj : m < j.val then X ((blockSuffix m).symm ⟨j, hj⟩) else 0)

/-- Dropping the block variables sends each of the first `m` variables to zero. -/
@[simp] theorem dropBlockVariables_below (m : ℕ) {j : ℕ+} (hj : j.val ≤ m) :
    dropBlockVariables R m (X j) = 0 := by
  rw [dropBlockVariables, aeval_X, dite_eq_right (not_lt_of_ge hj)]

/-- Dropping the block variables renumbers the variable at block position `j` as `X j`. -/
@[simp] theorem dropBlockVariables_at (m : ℕ) (j : ℕ+) :
    dropBlockVariables R m (X (blockPosition m j)) = X j := by
  rw [dropBlockVariables, aeval_X, dite_eq_left (lt_blockPosition m j)]
  exact congrArg X ((blockSuffix m).symm_apply_apply j)

/-- Dropping the block variables preserves the constant coefficient. -/
theorem dropBlockVariables_constant (m : ℕ) (p : MvPolynomial ℕ+ R) :
    constantCoeff (dropBlockVariables R m p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, constantCoeff_X, mul_zero]
    by_cases hj : j.val ≤ m
    · rw [dropBlockVariables_below R m hj, map_zero, mul_zero]
    · obtain ⟨j, rfl⟩ := exists_blockPosition (lt_of_not_ge hj)
      rw [dropBlockVariables_at, constantCoeff_X, mul_zero]

private theorem dropBlockVariables_swap (m : ℕ) (i : ℕ+) (p : MvPolynomial ℕ+ R) :
    dropBlockVariables R m (variableSwap R (blockPosition m i) (blockPosition m (i + 1)) p) =
      variableSwap R i (i + 1) (dropBlockVariables R m p) := by
  have h : (dropBlockVariables R m).comp
      (variableSwap R (blockPosition m i) (blockPosition m (i + 1))).toAlgHom =
      (variableSwap R i (i + 1)).toAlgHom.comp (dropBlockVariables R m) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    by_cases hj : j.val ≤ m
    · have hne (s : ℕ+) : j ≠ blockPosition m s :=
        fun e => (not_lt_of_ge hj) (e ▸ lt_blockPosition m s)
      rw [variableSwap_X_other _ _ _ (hne i) (hne (i + 1)), dropBlockVariables_below R m hj,
        map_zero]
    · obtain ⟨j, rfl⟩ := exists_blockPosition (lt_of_not_ge hj)
      rw [dropBlockVariables_at]
      by_cases h₀ : j = i
      · subst j
        simp only [variableSwap_X_left, dropBlockVariables_at]
      · by_cases h₁ : j = i + 1
        · subst j
          simp only [variableSwap_X_right, dropBlockVariables_at]
        · rw [variableSwap_X_other _ _ _ (fun he => h₀ (blockPosition_injective m he))
            (fun he => h₁ (blockPosition_injective m he)), dropBlockVariables_at,
            variableSwap_X_other _ _ _ h₀ h₁]
  exact DFunLike.congr_fun h p

private theorem ne_adjacent (i : ℕ+) : i ≠ i + 1 := by
  intro he
  have hv := congrArg PNat.val he
  change i.val = i.val + 1 at hv
  omega

/-- Dropping the block variables intertwines the divided difference at a block position with
the divided difference at its index. -/
theorem dropBlockVariables_divided (m : ℕ) (i : ℕ+) (p : MvPolynomial ℕ+ R) :
    dropBlockVariables R m (dividedDifference R (blockPosition m i) p) =
      dividedDifference R i (dropBlockVariables R m p) := by
  symm
  apply (variableDividedDifference_eq_iff (ne_adjacent i) _ _).mpr
  have h := congrArg (dropBlockVariables R m)
    (root_mul_variableDividedDifference (R := R) (ne_adjacent (blockPosition m i)) p)
  simpa only [dividedDifference, map_mul, map_sub, ← blockPosition_add_one, dropBlockVariables_at,
    dropBlockVariables_swap] using h

private theorem dropBlockVariables_word (m : ℕ) (word : List ℕ+) (p : MvPolynomial ℕ+ R) :
    dropBlockVariables R m (wordDividedDifference R (word.map (blockPosition m)) p) =
      wordDividedDifference R word (dropBlockVariables R m p) := by
  induction word with
  | nil => simp
  | cons i word ih => simp only [List.map_cons, wordDividedDifference_cons,
      LinearMap.comp_apply, dropBlockVariables_divided, ih]

/-- Dropping the block variables intertwines the divided difference of a shifted permutation
with that of the permutation. -/
theorem dropBlockVariables_permutation (m : ℕ) (w : FinitaryPerm ℕ+) (p : MvPolynomial ℕ+ R) :
    dropBlockVariables R m (permutationDividedDifference R (shiftBlockPerm m w) p) =
      permutationDividedDifference R w (dropBlockVariables R m p) := by
  have hr := (isReducedWordIn_lexFirst w).1
  have hS : IsReducedWord (shiftBlockPerm m w) (w.lexFirstReducedWord.map (blockPosition m)) := by
    constructor
    · rw [← shiftBlockPerm_word, hr.1]
    · rw [List.length_map, hr.2, shiftBlockPerm_length]
  rw [permutationDividedDifference_eq _ hS, permutationDividedDifference_eq _ hr]
  exact dropBlockVariables_word R m _ p

private theorem polynomial_eq_of_adjacent_and_constant {p q : MvPolynomial ℕ+ R}
    (hD : ∀ i, dividedDifference R i p = dividedDifference R i q)
    (hC : constantCoeff p = constantCoeff q) : p = q := by
  have hWord (word : List ℕ+) (h : word ≠ []) :
      wordDividedDifference R word p = wordDividedDifference R word q := by
    induction word with
    | nil => exact (h rfl).elim
    | cons i word ih =>
      cases word with
      | nil => simpa only [wordDividedDifference_cons, wordDividedDifference_nil,
          LinearMap.comp_apply, LinearMap.id_apply] using hD i
      | cons j word =>
        rw [wordDividedDifference_cons, LinearMap.comp_apply, LinearMap.comp_apply,
          ih (List.cons_ne_nil j word)]
  apply (schubertBasis R).repr.injective
  apply Finsupp.ext
  intro w
  simp only [schubertBasis_repr, schubertFunctional_apply]
  rw [permutationDividedDifference_eq _ (isReducedWordIn_lexFirst w).1]
  by_cases he : w.lexFirstReducedWord = []
  · simpa only [he, wordDividedDifference_nil, LinearMap.id_apply, constantCoeff_eq] using hC
  · rw [hWord w.lexFirstReducedWord he]

private theorem shiftBlockPerm_descent (m : ℕ) (w : FinitaryPerm ℕ+) (i : ℕ+) :
    HasDescent (shiftBlockPerm m w) (blockPosition m i) ↔ HasDescent w i := by
  unfold HasDescent
  rw [← blockPosition_add_one, shiftBlockPerm_at, shiftBlockPerm_at, blockPosition_lt_iff]

private theorem schubert_constant_of_nonidentity {w : FinitaryPerm ℕ+} (hw : w ≠ 1) :
    constantCoeff (schubert R w) = 0 := by
  rw [constantCoeff_eq]
  apply (schubert_isHomogeneous (R := R) w).coeff_eq_zero
  rw [map_zero]
  exact fun h => hw ((length_eq_zero_iff w).mp h.symm)

/-- A Schubert polynomial on a shifted block specializes to the original
Schubert polynomial when the preceding variables are set to zero. -/
theorem dropBlockVariables_schubert (m : ℕ) (w : FinitaryPerm ℕ+) :
    dropBlockVariables R m (schubert R (shiftBlockPerm m w)) = schubert R w := by
  have h (d : ℕ) : ∀ w : FinitaryPerm ℕ+, w.length = d →
      dropBlockVariables R m (schubert R (shiftBlockPerm m w)) = schubert R w := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro w hlen
      apply polynomial_eq_of_adjacent_and_constant
      · intro i
        rw [← dropBlockVariables_divided]
        by_cases hd : HasDescent w i
        · rw [divided_schubert_of_descent _ _ ((shiftBlockPerm_descent m w i).mpr hd),
            divided_schubert_of_descent _ _ hd, ← shiftBlockPerm_simple, ← shiftBlockPerm_mul]
          have hlt := length_mul_simple_of_descent w i hd
          apply ih _ _ _ rfl
          omega
        · have hs : ¬ HasDescent (shiftBlockPerm m w) (blockPosition m i) :=
            fun h => hd ((shiftBlockPerm_descent m w i).mp h)
          classical
          rw [divided_schubert, divided_schubert, ite_eq_right hs, ite_eq_right hd, map_zero]
      · rw [dropBlockVariables_constant]
        by_cases hw : w = 1
        · simp only [hw, shiftBlockPerm_one]
        · have hs : shiftBlockPerm m w ≠ 1 := by
            intro he
            apply hw
            apply (length_eq_zero_iff w).mp
            rw [← shiftBlockPerm_length m w, he, length_one]
          rw [schubert_constant_of_nonidentity R hs, schubert_constant_of_nonidentity R hw]
  exact h w.length w rfl

/-- Shifting three permutations together past a fixed prefix preserves their integral
Schubert coefficient. -/
theorem structureConst_shiftBlockPerm (m : ℕ) (u v w : FinitaryPerm ℕ+) :
    structureConst (shiftBlockPerm m u) (shiftBlockPerm m v) (shiftBlockPerm m w) =
      structureConst u v w := by
  simp only [structureConst, structureCoefficients_apply, schubertFunctional_apply,
    ← constantCoeff_eq]
  rw [← dropBlockVariables_constant ℤ m, dropBlockVariables_permutation, map_mul,
    dropBlockVariables_schubert, dropBlockVariables_schubert]

end Counting
