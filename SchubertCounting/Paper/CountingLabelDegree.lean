module

public import SchubertCounting.Paper.CountingLabelSpace
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# `M(q)` is multiaffine (§2.6)

"Its entries are multiaffine in `q`, since each parameter occurs in one shear and inversion of
a shear just changes its sign." For the formal parameters `q_1, …, q_d` (the variables of
`MvPolynomial (Fin d) ℂ`):
* `degreeOf_shearList_le`, `degreeOf_shearListInv_le`: the degree of an entry of a shear
  product in a variable is at most the sum of the degrees of the parameters;
* `degreeOf_formalMatrix_le`: every entry of `M(q)` has degree at most one in each variable;
* `degreeOf_det_rows_le`: a determinant of order `m` of rows of `M(q)` has degree at most `m` in
  each variable (used for the bound `α_e ∈ [-m, m]^ℓ(w)` in the proof of Theorem 1.5).
-/

@[expose] public section

namespace Counting

open MvPolynomial Matrix

variable {n : ℕ} {σ R : Type*} [CommRing R]

/-- The entries of the identity have degree zero. -/
theorem degreeOf_one_apply (v : σ) (r c : Fin n) :
    degreeOf v ((1 : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) r c) = 0 := by
  rw [Matrix.one_apply]
  split_ifs
  · exact degreeOf_one v
  · exact degreeOf_zero v

/-- The entries of a shear have degree at most that of its parameter. -/
theorem degreeOf_shear_apply_le (v : σ) (i j : Fin n) (a : MvPolynomial σ R) (r c : Fin n) :
    degreeOf v (shear i j a r c) ≤ degreeOf v a := by
  simp only [shear, Matrix.add_apply, Matrix.single_apply]
  refine (degreeOf_add_le v _ _).trans (max_le (by rw [degreeOf_one_apply]; exact Nat.zero_le _)
    ?_)
  split_ifs
  · exact le_rfl
  · rw [degreeOf_zero]; exact Nat.zero_le _

/-- The degree of an entry of a product is at most the sum of the degree bounds. -/
theorem degreeOf_mul_apply_le (v : σ) {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ R)}
    {a b : ℕ} (hA : ∀ r c, degreeOf v (A r c) ≤ a) (hB : ∀ r c, degreeOf v (B r c) ≤ b)
    (r c : Fin n) : degreeOf v ((A * B) r c) ≤ a + b := by
  rw [Matrix.mul_apply]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun k _ => ?_)
  exact (degreeOf_mul_le v _ _).trans (add_le_add (hA r k) (hB k c))

/-- **Degrees in a shear product**: an entry of `shearList` has degree at most the sum of the
degrees of the parameters of the omissions. -/
theorem degreeOf_shearList_le (v : σ) (τ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (p : ℕ → MvPolynomial σ R) (r c : Fin n) :
    degreeOf v (shearList τ word choices p r c) ≤
      ∑ j ∈ Finset.range (choices.count false), degreeOf v (p j) := by
  induction word generalizing τ choices p r c with
  | nil => simp only [shearList, degreeOf_one_apply]; exact Nat.zero_le _
  | cons i word ih =>
    cases choices with
    | nil => simp only [shearList, degreeOf_one_apply]; exact Nat.zero_le _
    | cons ch choices =>
      cases ch with
      | true => simpa [shearList] using ih _ choices p r c
      | false =>
        simp only [shearList, List.count_cons_self, Finset.sum_range_succ']
        rw [add_comm]
        exact degreeOf_mul_apply_le v (fun r c => degreeOf_shear_apply_le v _ _ _ r c)
          (fun r c => ih τ choices _ r c) r c

/-- **Degrees in an inverse shear product**, as for `shearList`. -/
theorem degreeOf_shearListInv_le (v : σ) (τ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (p : ℕ → MvPolynomial σ R) (r c : Fin n) :
    degreeOf v (shearListInv τ word choices p r c) ≤
      ∑ j ∈ Finset.range (choices.count false), degreeOf v (p j) := by
  induction word generalizing τ choices p r c with
  | nil => simp only [shearListInv, degreeOf_one_apply]; exact Nat.zero_le _
  | cons i word ih =>
    cases choices with
    | nil => simp only [shearListInv, degreeOf_one_apply]; exact Nat.zero_le _
    | cons ch choices =>
      cases ch with
      | true => simpa [shearListInv] using ih _ choices p r c
      | false =>
        simp only [shearListInv, List.count_cons_self, Finset.sum_range_succ']
        exact degreeOf_mul_apply_le v (fun r c => ih τ choices _ r c)
          (fun r c => (degreeOf_shear_apply_le v _ _ _ r c).trans (degreeOf_neg v _).le) r c

variable {d : ℕ}

/-- Each variable occurs at most once among the parameters of `X`. -/
theorem sum_degreeOf_xPart_le (dx N : ℕ) (v : Fin d) :
    ∑ j ∈ Finset.range N, degreeOf v (xPart dx (fun i => (X i : MvPolynomial (Fin d) ℂ)) j) ≤
      if v.val < dx then 1 else 0 := by
  have h : ∀ j, degreeOf v (xPart dx (fun i => (X i : MvPolynomial (Fin d) ℂ)) j) ≤
      if j = v.val ∧ v.val < dx then 1 else 0 := by
    intro j
    simp only [xPart]
    split_ifs with h1 h2
    · rw [degreeOf_X]
      split_ifs with h3
      · exact le_rfl
      · exact absurd (Fin.ext (by simp only; omega)) h3
    · rw [degreeOf_X]
      split_ifs with h3
      · have := congrArg Fin.val h3
        simp only at this
        exact absurd ⟨by omega, by omega⟩ h2
      · exact le_rfl
    · rw [degreeOf_one]; exact Nat.zero_le _
    · rw [degreeOf_one]
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  split_ifs with hv
  · simp only [hv, and_true]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp
  · simp [hv]

/-- Each variable occurs at most once among the parameters of `Y`. -/
theorem sum_degreeOf_yPart_le (dx N : ℕ) (v : Fin d) :
    ∑ j ∈ Finset.range N, degreeOf v (yPart dx (fun i => (X i : MvPolynomial (Fin d) ℂ)) j) ≤
      if dx ≤ v.val then 1 else 0 := by
  have h : ∀ j, degreeOf v (yPart dx (fun i => (X i : MvPolynomial (Fin d) ℂ)) j) ≤
      if j = v.val - dx ∧ dx ≤ v.val then 1 else 0 := by
    intro j
    simp only [yPart]
    split_ifs with h1 h2
    · rw [degreeOf_X]
      split_ifs <;> simp
    · rw [degreeOf_X]
      split_ifs with h3
      · have := congrArg Fin.val h3
        simp only at this
        exact absurd ⟨by omega, by omega⟩ h2
      · exact le_rfl
    · rw [degreeOf_one]; exact Nat.zero_le _
    · rw [degreeOf_one]
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  split_ifs with hv
  · simp only [hv, and_true]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp
  · simp [hv]

/-- **`M(q)` is multiaffine**: every entry of `M(q)` at the formal parameters has degree at
most one in each variable. -/
theorem degreeOf_formalMatrix_le (a a' z : Equiv.Perm (Fin n)) (v : Fin d) (e : LowerPos n)
    (f : AllowedPos z) :
    degreeOf v (paramMatrix a a' z (fun i => (X i : MvPolynomial (Fin d) ℂ)) e f) ≤ 1 := by
  simp only [paramMatrix, spaceMap, shearX, shearXInv]
  refine (degreeOf_mul_le v _ _).trans ?_
  have h1 := (degreeOf_shearList_le v 1 (insertionWord a) (scanChoices a z)
    (xPart (paramCount a z) fun i => (X i : MvPolynomial (Fin d) ℂ)) e.row f.1.row).trans
    (sum_degreeOf_xPart_le (paramCount a z) _ v)
  have h2 := (degreeOf_shearListInv_le v 1 (insertionWord a') (scanChoices a' z)
    (yPart (paramCount a z) fun i => (X i : MvPolynomial (Fin d) ℂ)) f.1.col e.col).trans
    (sum_degreeOf_yPart_le (paramCount a z) _ v)
  refine (add_le_add h1 h2).trans ?_
  split_ifs <;> omega

/-- A determinant with entries of degree at most one in `v` has degree at most its order. -/
theorem degreeOf_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ R)) (v : σ) (h : ∀ i j, degreeOf v (A i j) ≤ 1) :
    degreeOf v A.det ≤ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun τ _ => ?_)
  have hp : degreeOf v (∏ i, A (τ i) i) ≤ Fintype.card ι := by
    refine (degreeOf_prod_le v _ _).trans ?_
    calc ∑ i, degreeOf v (A (τ i) i) ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ => h _ _
      _ = Fintype.card ι := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, degreeOf_neg]; exact hp

/-- **Determinants of rows of `M(q)`**: a determinant of order `m` whose rows are rows of `M(q)`
has degree at most `m` in each variable, so every exponent in its support is at most `m`. -/
theorem degreeOf_det_rows_le (a a' z : Equiv.Perm (Fin n)) (rows : AllowedPos z → LowerPos n)
    (v : Fin d) :
    degreeOf v ((paramMatrix a a' z (fun i => (X i : MvPolynomial (Fin d) ℂ))).submatrix
      rows id).det ≤ Fintype.card (AllowedPos z) :=
  degreeOf_det_le _ v fun _ _ => degreeOf_formalMatrix_le a a' z v _ _

end Counting
