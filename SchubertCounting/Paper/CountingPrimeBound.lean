module

public import SchubertCounting.Paper.CountingPrimeScalar
public import SchubertCounting.Paper.CountingPrimeNorm

/-!
# The coefficient bound `B₀ = s! M₀^s`

The sum of the absolute values of the integer coefficients of any entry of `H` or `E` is at most
`M₀`, since each subset of the shears of `X` contributes at most one signed monomial to an
entry. The determinant expansion gives the common coefficient bound `B₀ = s! M₀^s`.

* `rowAbs_shearList`, `rowAbs_shearListInv`: a product of `k` shears `I + E_{ij}(c)` with
  `absSum c ≤ 1` has row sums of `absSum` at most `2^k`;
* `absSum_formalMatZ_le`: the entries of `M(q)` have `absSum ≤ 2^d`, `d` the number of parameters;
* `absSum_anchorDetZ_le`, `absSum_cramerNumZ_le`: `absSum` of `Δ₀` and of the numerators is at most
  `coeffBound N = (N+1)! (2^N)^{N+1}` for `N = numLower n`;
* `abs_scalarDelta_le`, `abs_scaledNum_le`: the coefficients of `Δ(π)` and of `𝒩(π)` are bounded
  by the same number; the external monomials only translate exponents.
-/

@[expose] public section

namespace Counting

open MvPolynomial Finset

variable {σ : Type*}

/-- The row sums of `absSum` of a square matrix are at most `c`. -/
def RowAbsLe {ι : Type*} [Fintype ι] (A : Matrix ι ι (MvPolynomial σ ℤ)) (c : ℕ) : Prop :=
  ∀ i, ∑ j, absSum (A i j) ≤ c

/-- The identity matrix has row sums of absolute values at most `1`. -/
theorem rowAbs_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    RowAbsLe (1 : Matrix ι ι (MvPolynomial σ ℤ)) 1 := fun i => by
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, absSum_zero])
    (fun h => absurd (mem_univ i) h), Matrix.one_apply_eq, absSum_one]

/-- The row bound is monotone. -/
theorem rowAbs_mono {ι : Type*} [Fintype ι] {A : Matrix ι ι (MvPolynomial σ ℤ)} {a b : ℕ}
    (hA : RowAbsLe A a) (hab : a ≤ b) : RowAbsLe A b := fun i => (hA i).trans hab

/-- Row bounds multiply under matrix products. -/
theorem rowAbs_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι (MvPolynomial σ ℤ)} {a b : ℕ}
    (hA : RowAbsLe A a) (hB : RowAbsLe B b) : RowAbsLe (A * B) (a * b) := fun i => by
  calc ∑ j, absSum ((A * B) i j) ≤ ∑ j, ∑ k, absSum (A i k) * absSum (B k j) :=
        sum_le_sum fun j _ => by
          rw [Matrix.mul_apply]
          exact (absSum_sum_le _ _).trans (sum_le_sum fun k _ => absSum_mul_le _ _)
    _ = ∑ k, absSum (A i k) * ∑ j, absSum (B k j) := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ k, absSum (A i k) * b := sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hB k)
    _ = (∑ k, absSum (A i k)) * b := by rw [Finset.sum_mul]
    _ ≤ a * b := Nat.mul_le_mul_right _ (hA i)

/-- A shear with a coefficient of norm at most `1` has row bound `2`. -/
theorem rowAbs_shear {k : ℕ} (i j : Fin k) {c : MvPolynomial σ ℤ} (hc : absSum c ≤ 1) :
    RowAbsLe (shear i j c) 2 := fun r => by
  calc ∑ l, absSum (shear i j c r l)
      ≤ ∑ l, (absSum ((1 : Matrix (Fin k) (Fin k) (MvPolynomial σ ℤ)) r l) +
          absSum (Matrix.single i j c r l)) :=
        sum_le_sum fun l _ => by rw [shear, Matrix.add_apply]; exact absSum_add_le _ _
    _ = ∑ l, absSum ((1 : Matrix (Fin k) (Fin k) (MvPolynomial σ ℤ)) r l) +
          ∑ l, absSum (Matrix.single i j c r l) := sum_add_distrib
    _ ≤ 1 + 1 := by
        refine Nat.add_le_add (rowAbs_one r) ?_
        rw [Finset.sum_eq_single j (fun l _ hl => by
            rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hl), absSum_zero])
          (fun h => absurd (mem_univ j) h)]
        by_cases hr : i = r
        · subst hr; rw [Matrix.single_apply_same]; exact hc
        · rw [Matrix.single_apply_of_row_ne hr, absSum_zero]; exact Nat.zero_le _

/-- A shear product `X(q)` with `absSum q_j ≤ 1` has row sums at most `2^k`, `k` the number of
shears (the omitted letters). -/
theorem rowAbs_shearList {k : ℕ} (τ : Equiv.Perm (Fin k)) (word : List (Fin (k - 1)))
    (choices : List Bool) (q : ℕ → MvPolynomial σ ℤ) (hq : ∀ j, absSum (q j) ≤ 1) :
    RowAbsLe (shearList τ word choices q) (2 ^ choices.count false) := by
  induction word generalizing τ choices q with
  | nil => simpa [shearList] using rowAbs_mono (rowAbs_one (ι := Fin k) (σ := σ)) Nat.one_le_two_pow
  | cons i word ih =>
    cases choices with
    | nil => simpa [shearList] using rowAbs_one (ι := Fin k) (σ := σ)
    | cons b choices =>
      cases b with
      | true => simpa [shearList] using ih (τ * adjSwap i) choices q hq
      | false =>
        rw [shearList, List.count_cons_self, pow_succ, mul_comm]
        exact rowAbs_mul (rowAbs_shear _ _ (hq 0)) (ih τ choices _ fun j => hq (j + 1))

/-- The same for the inverse products. -/
theorem rowAbs_shearListInv {k : ℕ} (τ : Equiv.Perm (Fin k)) (word : List (Fin (k - 1)))
    (choices : List Bool) (q : ℕ → MvPolynomial σ ℤ) (hq : ∀ j, absSum (q j) ≤ 1) :
    RowAbsLe (shearListInv τ word choices q) (2 ^ choices.count false) := by
  induction word generalizing τ choices q with
  | nil =>
    simpa [shearListInv] using rowAbs_mono (rowAbs_one (ι := Fin k) (σ := σ)) Nat.one_le_two_pow
  | cons i word ih =>
    cases choices with
    | nil => simpa [shearListInv] using rowAbs_one (ι := Fin k) (σ := σ)
    | cons b choices =>
      cases b with
      | true => simpa [shearListInv] using ih (τ * adjSwap i) choices q hq
      | false =>
        rw [shearListInv, List.count_cons_self, pow_succ]
        exact rowAbs_mul (ih τ choices _ fun j => hq (j + 1))
          (rowAbs_shear _ _ (by rw [absSum_neg]; exact hq 0))

/-- An entry is bounded by the row bound (used for the coefficient bound). -/
theorem absSum_le_of_rowAbs {ι : Type*} [Fintype ι] {A : Matrix ι ι (MvPolynomial σ ℤ)} {c : ℕ}
    (hA : RowAbsLe A c) (i j : ι) : absSum (A i j) ≤ c :=
  (Finset.single_le_sum (f := fun j => absSum (A i j)) (fun _ _ => Nat.zero_le _)
    (mem_univ j)).trans (hA i)

/-- The coefficient bound `(N+1)! (2^N)^{N+1}`, with `N = numLower n` for both `s` and the
number of parameters. -/
def coeffBound (N : ℕ) : ℕ := (N + 1).factorial * (2 ^ N) ^ (N + 1)

/-- The `x`-part of a parameter has norm at most `1`. -/
theorem absSum_xPart (dx : ℕ) {d : ℕ} (j : ℕ) :
    absSum (xPart dx (fun i : Fin d => (X i : MvPolynomial (Fin d) ℤ)) j) ≤ 1 := by
  unfold xPart; split_ifs <;> simp [absSum_X, absSum_one]

/-- The `y`-part of a parameter has norm at most `1`. -/
theorem absSum_yPart (dx : ℕ) {d : ℕ} (j : ℕ) :
    absSum (yPart dx (fun i : Fin d => (X i : MvPolynomial (Fin d) ℤ)) j) ≤ 1 := by
  unfold yPart; split_ifs <;> simp [absSum_X, absSum_one]

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- **The entries of `M(q)`** have `absSum ≤ 2^d`: each subset of the shears contributes at most
one signed monomial. -/
theorem absSum_formalMatZ_le (e : LowerPos n) (f : AllowedPos z) :
    absSum (formalMatZ a a' z e f) ≤ 2 ^ numParams a a' z := by
  rw [formalMatZ, paramMatrix, spaceMap, numParams, pow_add]
  refine (absSum_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
  · exact absSum_le_of_rowAbs (rowAbs_shearList _ _ _ _ (absSum_xPart _)) _ _
  · exact absSum_le_of_rowAbs (rowAbs_shearListInv _ _ _ _ (absSum_yPart _)) _ _

variable {a a' z} {L : Label n (numParams a a' z)}

/-- `m! M^m ≤ (N+1)! (2^N)^{N+1}`. -/
theorem le_coeffBound {m d N : ℕ} (hm : m ≤ N + 1) (hd : d ≤ N) :
    m.factorial * (2 ^ d) ^ m ≤ coeffBound N :=
  Nat.mul_le_mul (Nat.factorial_le hm)
    ((Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos hd) _).trans
      (Nat.pow_le_pow_right (Nat.one_le_two_pow) hm))

/-- **The coefficient bound for `Δ₀`.** -/
theorem absSum_anchorDetZ_le (hL : L.IsLabel z) :
    absSum (anchorDetZ a a' z L) ≤ coeffBound (numLower n) := by
  classical
  refine (absSum_det_le _ fun i j => absSum_formalMatZ_le a a' z _ _).trans
    (le_coeffBound ((card_allowedPos_le z).trans (Nat.le_succ _)) (le_numLower hL))

/-- **The coefficient bound for the numerators** `M adj(M_J)`: by the row replacement each cofactor
is a determinant with the same entry bound. -/
theorem absSum_cramerNumZ_le (hL : L.IsLabel z) (e : LowerPos n) (f : AllowedPos z) :
    absSum (cramerNumZ a a' z L e f) ≤ coeffBound (numLower n) := by
  classical
  set m := Fintype.card (AllowedPos z)
  set M := 2 ^ numParams a a' z
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have hadj : ∀ k, absSum (Matrix.adjugate ((formalMatZ a a' z).submatrix (anchorRows z L) id)
      k f) ≤ m.factorial * M ^ m := fun k => by
    rw [Matrix.adjugate_apply]
    refine absSum_det_le _ fun i j => ?_
    by_cases hi : i = f
    · subst hi
      rw [Matrix.updateRow_self, Pi.single_apply]
      split_ifs
      · rw [absSum_one]; exact hM
      · rw [absSum_zero]; exact Nat.zero_le _
    · rw [Matrix.updateRow_ne hi]; exact absSum_formalMatZ_le a a' z _ _
  rw [cramerNumZ, Matrix.mul_apply]
  refine (absSum_sum_le _ _).trans ?_
  calc ∑ k, absSum (formalMatZ a a' z e k *
        Matrix.adjugate ((formalMatZ a a' z).submatrix (anchorRows z L) id) k f)
      ≤ ∑ _k : AllowedPos z, M * (m.factorial * M ^ m) :=
        Finset.sum_le_sum fun k _ => (absSum_mul_le _ _).trans
          (Nat.mul_le_mul (absSum_formalMatZ_le a a' z _ _) (hadj k))
    _ = (m * m.factorial) * M ^ (m + 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ]; ring
    _ ≤ (m + 1).factorial * M ^ (m + 1) := by
        refine Nat.mul_le_mul_right _ ?_
        rw [Nat.factorial_succ]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ coeffBound (numLower n) :=
        le_coeffBound (Nat.succ_le_succ (card_allowedPos_le z)) (le_numLower hL)

/-- The coefficients of the cost substitution are bounded by `absSum`. -/
theorem natAbs_costPoly_le {d : ℕ} (κ : Fin d → ℤ) (c : ℤ) (f : MvPolynomial (Fin d) ℤ) (k : ℤ) :
    (costPoly κ c f k).natAbs ≤ absSum f := by
  rw [costPoly_apply]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  split_ifs <;> simp

/-- **The coefficients of `Δ(π)` satisfy the coefficient bound.** -/
theorem abs_scalarDelta_le (hL : L.IsLabel z) (κ : Fin (numParams a a' z) → ℤ) (k : ℤ) :
    |scalarDelta a a' z L κ k| ≤ coeffBound (numLower n) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (natAbs_costPoly_le _ _ _ k).trans (absSum_anchorDetZ_le hL)

/-- **The coefficients of the scaled numerators satisfy the coefficient bound.** -/
theorem abs_scaledNum_le (hL : L.IsLabel z) (κ : Fin (numParams a a' z) → ℤ)
    (τ : LowerPos n → ℤ) (e : LowerPos n) (f : AllowedPos z) (k : ℤ) :
    |scaledNum a a' z L κ τ e f k| ≤ coeffBound (numLower n) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (natAbs_costPoly_le _ _ _ k).trans (absSum_cramerNumZ_le hL e f)

end Counting
