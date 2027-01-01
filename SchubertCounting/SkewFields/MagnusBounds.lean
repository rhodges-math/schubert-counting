module

public import SchubertCounting.SkewFields.MagnusSearch
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Size bounds for the Magnus comparison

The bit lengths in the comparison are polynomial. For a word `x` of length `L`:

* the transition matrices have entries `0, ±1` (`SkewFields.abs_magnusEntry_le`), so a word
  column of length `m` has entries at most `(L + 1)^m` (`SkewFields.abs_wordCol_le`);
* every basis of word columns has at most `L + 1` vectors (`SkewFields.length_colBasis_le`), so
  each level has at most `|ι| (L + 1)` candidates;
* the Gram matrices of the span tests have entries at most `(L + 1) U²` for vectors with
  entries at most `U` (`SkewFields.abs_gram_rowsOf_le`); the values of the fraction-free
  elimination are bordered minors of these, bounded by `LinearProgramming.minorBound`
  (`LinearProgramming.abs_borderedMinor_le_minorBound`).
-/

@[expose] public section

namespace SkewFields

open Matrix Finset LinearProgramming

variable {ι : Type*} [LinearOrder ι]

/-- The step coefficients are `0, ±1`. -/
theorem abs_stepCoeff_le (x : List (ι × Bool)) (j : ι) (s : ℕ) : |stepCoeff x j s| ≤ 1 := by
  unfold stepCoeff
  rcases x[s]? with _ | ⟨i, _ | _⟩ <;> simp only [] <;> (try split_ifs) <;> simp

/-- The loop coefficients are `0, -1`. -/
theorem abs_loopCoeff_le (x : List (ι × Bool)) (j : ι) (s : ℕ) : |loopCoeff x j s| ≤ 1 := by
  unfold loopCoeff
  rcases x[s]? with _ | ⟨i, _ | _⟩ <;> simp only [] <;> (try split_ifs) <;> simp

/-- The transition matrices have entries `0, ±1`. -/
theorem abs_magnusEntry_le (x : List (ι × Bool)) (j : ι) (t u : ℕ) :
    |magnusEntry x j t u| ≤ 1 := by
  unfold magnusEntry
  by_cases htu : t < u
  · rw [ite_eq_left htu, ite_eq_right (by omega), add_zero]
    exact abs_stepCoeff_le x j _
  · rw [ite_eq_right htu, zero_add]
    split_ifs
    · exact abs_loopCoeff_le x j _
    · simp

/-- **Word columns of length `m` have entries at most `(L + 1)^m`.** -/
theorem abs_wordCol_le (x : List (ι × Bool)) (μ : List ι) (t : Fin (x.length + 1)) :
    |wordCol x μ t| ≤ ((x.length + 1 : ℕ) : ℤ) ^ μ.length := by
  induction μ generalizing t with
  | nil => simp [wordCol_nil]
  | cons j μ ih =>
    rw [wordCol_cons, List.length_cons, pow_succ, mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u, |magnusMat x j t u * wordCol x μ u|
        ≤ ∑ _u : Fin (x.length + 1), ((x.length + 1 : ℕ) : ℤ) ^ μ.length := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [abs_mul]
          calc |magnusMat x j t u| * |wordCol x μ u|
              ≤ 1 * ((x.length + 1 : ℕ) : ℤ) ^ μ.length :=
                mul_le_mul (abs_magnusEntry_le x j t u) (ih u) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = _ := by simp [mul_comm]

variable {D : ℕ}

/-- Independent vectors of length `D` number at most `D`. -/
theorem length_le_of_indepList {B : List (Fin D → ℤ)} (h : IndepList B) : B.length ≤ D := by
  have hli : LinearIndependent ℚ fun a : Fin B.length => fun j : Fin D => (rowsOf B a j : ℚ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := h g fun j => by
      have := congrFun hg j
      simpa [Finset.sum_apply, smul_eq_mul] using this
    exact congrFun this a
  simpa using hli.fintype_card_le_finrank

/-- Gram entries of vectors with entries at most `U`. -/
theorem abs_gram_rowsOf_le {B : List (Fin D → ℤ)} {U : ℤ} (hU : 0 ≤ U)
    (hB : ∀ b ∈ B, ∀ t, |b t| ≤ U) (a c : ℕ) : |gram (rowsOf B) D a c| ≤ D * U ^ 2 := by
  have hrow : ∀ a t, |rowsOf B a t| ≤ U := by
    intro a t
    unfold rowsOf
    split_ifs with ht
    · by_cases ha : a < B.length
      · rw [List.getD_eq_getElem _ _ ha]
        exact hB _ (List.getElem_mem _) _
      · rw [List.getD_eq_default _ _ (by omega)]
        simpa using hU
    · simpa using hU
  unfold gram
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin D, |rowsOf B a j * rowsOf B c j| ≤ ∑ _j : Fin D, U ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, sq]
        exact mul_le_mul (hrow a j) (hrow c j) (abs_nonneg _) hU
    _ = D * U ^ 2 := by simp

variable [Fintype ι]

/-- **The bases have at most `L + 1` vectors.** -/
theorem length_colBasis_le (x : List (ι × Bool)) (m : ℕ) :
    (colBasis x m).length ≤ x.length + 1 := by
  cases m with
  | zero => simp [colBasis]
  | succ m => exact length_le_of_indepList (greedyBasis_spec _).1

end SkewFields
