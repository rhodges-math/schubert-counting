module

public import SchubertCounting.SkewFields.NCSeries
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # The Magnus expansion of the free group

The Magnus expansion sends the generator `U_i` of the free group `F` on `ι` to `1 + ξ_i` in the
power series in noncommuting variables `ξ_i` over `ℤ`, and `U_i⁻¹` to the geometric series
`∑_k (-ξ_i)^k`. It is a group homomorphism `F →* ℤ⟨⟨ξ⟩⟩ˣ`
(`SkewFields.magnus`).

It is injective (`SkewFields.magnus_injective`), by the run argument: write a
nonidentity element as `U_{i_1}^{e_1} ⋯ U_{i_r}^{e_r}` with consecutive indices different and all
`e_j ≠ 0` (`SkewFields.exists_runs`). A monomial with `r` runs must take one run from each factor,
so the coefficient at `ξ_{i_1} ⋯ ξ_{i_r}` is `∏ e_j ≠ 0` (`SkewFields.NCSeries.coeff_prod_runs`).
-/

@[expose] public section

namespace SkewFields

namespace NCSeries

open Finset

variable {ι R : Type*} [DecidableEq ι] [Ring R]

/-- The variable `ξ_i`. -/
def X (i : ι) : NCSeries ι R := fun w => if w = [i] then 1 else 0

/-- The geometric series `∑_k (-ξ_i)^k`, the inverse of `1 + ξ_i`. -/
def geomX (i : ι) : NCSeries ι R := fun w => if ∀ x ∈ w, x = i then (-1) ^ w.length else 0

/-- A series in the single variable `ξ_c`: its support consists of powers of `ξ_c`. -/
def IsSingleVar (c : ι) (f : NCSeries ι R) : Prop := ∀ w, f.coeff w ≠ 0 → ∀ x ∈ w, x = c

/-- The coefficients of the variable `ξ_i`. -/
theorem coeff_X (i : ι) (w : List ι) : (X i : NCSeries ι R).coeff w = if w = [i] then 1 else 0 :=
  rfl

/-- The coefficients of the geometric series `∑_k (-ξ_i)^k`. -/
theorem coeff_geomX (i : ι) (w : List ι) :
    (geomX i : NCSeries ι R).coeff w = if ∀ x ∈ w, x = i then (-1) ^ w.length else 0 := rfl

omit [DecidableEq ι] in
/-- The coefficient of a product at a word of length one. -/
theorem coeff_mul_singleton (f g : NCSeries ι R) (a : ι) :
    (f * g).coeff [a] = f.coeff [] * g.coeff [a] + f.coeff [a] * g.coeff [] := by
  simp [coeff_mul, sum_range_succ]

/-- The coefficients of `ξ_i f` at a nonempty word. -/
theorem coeff_X_mul_cons (i a : ι) (f : NCSeries ι R) (v : List ι) :
    (X i * f).coeff (a :: v) = if a = i then f.coeff v else 0 := by
  rw [coeff_mul, sum_eq_single 1]
  · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      coeff_X, List.cons.injEq, and_true]
    by_cases h : a = i <;> simp [h]
  · intro j hj hj1
    have hne : (a :: v).take j ≠ [i] := by
      rcases j with _ | _ | j
      · simp
      · exact absurd rfl hj1
      · intro h
        rw [List.take_succ_cons, List.cons.injEq, List.take_eq_nil_iff] at h
        rcases h.2 with h' | h'
        · omega
        · subst h'; simp at hj
    rw [coeff_X, ite_eq_right hne, zero_mul]
  · simp

/-- The constant term of `ξ_i f` is zero. -/
theorem coeff_X_mul_nil (i : ι) (f : NCSeries ι R) : (X i * f).coeff [] = 0 := by
  simp [coeff_mul, coeff_X]

/-- The coefficients of `f ξ_i`: those of `f` with a final `i` removed, and zero at words not ending
in `i`. -/
theorem coeff_mul_X (i : ι) (f : NCSeries ι R) (w : List ι) :
    (f * X i).coeff w =
      if w.drop (w.length - 1) = [i] then f.coeff (w.take (w.length - 1)) else 0 := by
  rw [coeff_mul, sum_eq_single (w.length - 1)]
  · by_cases h : w.drop (w.length - 1) = [i] <;> simp [coeff_X, h]
  · intro j hj hj1
    have hne : w.drop j ≠ [i] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_singleton] at this
      omega
    rw [coeff_X, ite_eq_right hne, mul_zero]
  · intro h
    simp at h

/-- `(1 + ξ_i) ∑_k (-ξ_i)^k = 1`. -/
theorem one_add_X_mul_geomX (i : ι) : (1 + X i) * geomX i = (1 : NCSeries ι R) := by
  ext w
  rw [add_mul, one_mul, coeff_add]
  cases w with
  | nil => simp [coeff_X_mul_nil, coeff_geomX, coeff_one]
  | cons a v =>
    rw [coeff_X_mul_cons, coeff_one, ite_eq_right (List.cons_ne_nil a v)]
    by_cases ha : a = i
    · subst ha
      rw [ite_eq_left rfl, coeff_geomX, coeff_geomX]
      by_cases hv : ∀ x ∈ v, x = a
      · have h1 : ∀ x ∈ a :: v, x = a := by simpa using hv
        rw [ite_eq_left h1, ite_eq_left hv, List.length_cons, pow_succ, mul_neg_one,
          neg_add_cancel]
      · have h1 : ¬∀ x ∈ a :: v, x = a := by simpa using hv
        rw [ite_eq_right h1, ite_eq_right hv, add_zero]
    · have h1 : ¬∀ x ∈ a :: v, x = i := fun h => ha (h a List.mem_cons_self)
      rw [ite_eq_right ha, coeff_geomX, ite_eq_right h1, add_zero]

/-- `(∑_k (-ξ_i)^k) (1 + ξ_i) = 1`. -/
theorem geomX_mul_one_add_X (i : ι) : geomX i * (1 + X i) = (1 : NCSeries ι R) := by
  ext w
  rw [mul_add, mul_one, coeff_add, coeff_mul_X]
  rcases w.eq_nil_or_concat with rfl | ⟨v, a, rfl⟩
  · simp [coeff_geomX, coeff_one]
  · rw [List.concat_eq_append]
    have hl : (v ++ [a]).length - 1 = v.length := by simp
    rw [hl, List.drop_left, List.take_left, coeff_one,
      ite_eq_right (show ¬(v ++ [a] = []) by simp), coeff_geomX, coeff_geomX]
    simp only [List.singleton_inj]
    by_cases ha : a = i
    · subst ha
      rw [ite_eq_left rfl]
      by_cases hv : ∀ x ∈ v, x = a
      · have h1 : ∀ x ∈ v ++ [a], x = a := fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hv x hx
          · simpa using hx
        rw [ite_eq_left h1, ite_eq_left hv, List.length_append, List.length_singleton,
          pow_succ, mul_neg_one, neg_add_cancel]
      · have h1 : ¬∀ x ∈ v ++ [a], x = a := by simpa using hv
        rw [ite_eq_right h1, ite_eq_right hv, add_zero]
    · have h1 : ¬∀ x ∈ v ++ [a], x = i := by simp [ha]
      rw [ite_eq_right ha, ite_eq_right h1, add_zero]

omit [DecidableEq ι] in
/-- Series in the single variable `ξ_c` are closed under multiplication. -/
theorem isSingleVar_mul {c : ι} {f g : NCSeries ι R} (hf : IsSingleVar c f)
    (hg : IsSingleVar c g) : IsSingleVar c (f * g) := by
  intro w hw x hx
  rw [coeff_mul] at hw
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hw
  rw [← List.take_append_drop j w, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hf _ (left_ne_zero_of_mul hj) x hx
  · exact hg _ (right_ne_zero_of_mul hj) x hx

omit [DecidableEq ι] in
/-- The series `1` is a series in any single variable. -/
theorem isSingleVar_one (c : ι) : IsSingleVar c (1 : NCSeries ι R) := by
  intro w hw x hx
  rw [coeff_one] at hw
  split_ifs at hw with h
  · subst h; simp at hx
  · exact absurd rfl hw

/-- `1 + ξ_c` is a series in the single variable `ξ_c`. -/
theorem isSingleVar_one_add_X (c : ι) : IsSingleVar c (1 + X c : NCSeries ι R) := by
  intro w hw x hx
  by_cases h : w = []
  · subst h; simp at hx
  · have : (X c : NCSeries ι R).coeff w ≠ 0 := by simpa [coeff_one, h] using hw
    have hw' : w = [c] := by by_contra h'; exact this (by simp [coeff_X, h'])
    subst hw'
    simpa using hx

/-- The geometric series `∑_k (-ξ_c)^k` is a series in the single variable `ξ_c`. -/
theorem isSingleVar_geomX (c : ι) : IsSingleVar c (geomX c : NCSeries ι R) := by
  intro w hw
  by_contra h
  exact hw (by simp [coeff_geomX, h])

end NCSeries

end SkewFields
