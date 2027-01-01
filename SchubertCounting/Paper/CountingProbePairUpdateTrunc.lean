module

public import SchubertCounting.Paper.CountingBitStepSetup
public import SchubertCounting.Paper.CountingPreserveOutput

/-! # Truncated tables and coefficient systems over `K` (Proposition 8.35)

The computation of Proposition 8.35 works with finitely many coefficient matrices over `K`. This
module provides the coefficient level of that computation.

* `truncConv S x n = ∑_{j ≤ n} S_{n-j} x_j`: coefficient `n` of a product of integral series
  (`laurCoeffMat_mul_conv`).
* `IsTruncSol k S r x`: the coefficients `x_0, …, x_{k-1}` solve the congruence `S x ≡ r`
  modulo `π^k`. Equating the coefficients of `1, π, …, π^{k-1}` gives this block lower triangular
  linear system over `K`.
* `trunc_update`: if a congruence over `K((π))` has an integral solution and every integral
  solution satisfies a second congruence, then the system over `K` is consistent and every one
  of its solutions gives the coefficients of the second congruence.
* `PTable`: a truncated table, an integer `d` (stored as `ord`) with a list of coefficient
  matrices. `IsTable k T M` says that `d` is the minimum entry order of `M` and that the list
  is `π^{-d} M mod π^k` (the matrix (8.36)).
* `firstNz`, `finishTable`, `isTable_finish`: the least exponent with a nonzero coefficient, and
  the passage from (8.37) to the updated table in the last paragraph of the proof of
  Proposition 8.35.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields BitStep Preserve

variable {K : Type} [Field K] {ι κ μ ν : Type*}

section Coefficients

/-- **Coefficient `n` of a product**: `∑_{j ≤ n} S_{n-j} x_j`. -/
def truncConv [Fintype κ] (S : ℕ → Matrix ι κ K) (x : ℕ → Matrix κ μ K) (n : ℕ) :
    Matrix ι μ K :=
  ∑ j ∈ Finset.range (n + 1), S (n - j) * x j

/-- **The coefficient system of a congruence modulo `π^k`**: `x_0, …, x_{k-1}` satisfy
`∑_{j ≤ n} S_{n-j} x_j = r_n` for `0 ≤ n < k`. -/
def IsTruncSol [Fintype κ] (k : ℕ) (S : ℕ → Matrix ι κ K) (r : ℕ → Matrix ι μ K)
    (x : ℕ → Matrix κ μ K) : Prop :=
  ∀ n < k, truncConv S x n = r n

/-- Coefficient `n` of a product only uses the coefficients up to `n`. -/
theorem truncConv_congr [Fintype κ] {S S' : ℕ → Matrix ι κ K} {x x' : ℕ → Matrix κ μ K}
    {n : ℕ} (hS : ∀ j ≤ n, S j = S' j) (hx : ∀ j ≤ n, x j = x' j) :
    truncConv S x n = truncConv S' x' n :=
  Finset.sum_congr rfl fun j hj => by
    rw [hS _ (Nat.sub_le _ _), hx _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- **Coefficients of a product of integral matrices** (finite convolution). -/
theorem laurCoeffMat_mul_conv [Fintype κ] {A : Matrix ι κ (Laur K)} {B : Matrix κ μ (Laur K)}
    (hA : IsIntMat A) (hB : IsIntMat B) (n : ℕ) :
    laurCoeffMat (A * B) n =
      truncConv (fun j => laurCoeffMat A j) (fun j => laurCoeffMat B j) n := by
  rw [laurCoeffMat_mul hA hB, truncConv, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (b : ℕ) ≤ n := Nat.le_of_lt_succ b.isLt
  rw [Nat.cast_sub hb]

/-- Congruent matrices modulo `π^k` have equal coefficients below `k`. -/
theorem coeff_eq_of_modPi {k : ℕ} {X Y : Matrix ι κ (Laur K)} (h : ModPi k X Y) {n : ℤ}
    (hn : n < k) : laurCoeffMat X n = laurCoeffMat Y n := by
  refine Matrix.ext fun i j => ?_
  have h1 := h i j (n - k) (by omega)
  change coeffL (piPow (-(k : ℤ)) * (X i j - Y i j)) (n - k) = 0 at h1
  rw [coeffL_piPow_mul, coeffL_sub, sub_neg_eq_add, sub_add_cancel, sub_eq_zero] at h1
  exact h1

/-- Integral matrices with equal coefficients below `k` are congruent modulo `π^k`. -/
theorem modPi_of_coeff {k : ℕ} {X Y : Matrix ι κ (Laur K)} (hX : IsIntMat X) (hY : IsIntMat Y)
    (h : ∀ n : ℕ, n < k → laurCoeffMat X n = laurCoeffMat Y n) : ModPi k X Y := by
  intro i j t ht
  change coeffL (piPow (-(k : ℤ)) * (X i j - Y i j)) t = 0
  rw [coeffL_piPow_mul, coeffL_sub, sub_neg_eq_add, sub_eq_zero]
  by_cases h0 : t + k < 0
  · rw [hX i j _ h0, hY i j _ h0]
  · have hn : t + k = ((t + k).toNat : ℕ) := (Int.toNat_of_nonneg (by omega)).symm
    have h2 := congrFun (congrFun (h (t + k).toNat (by omega)) i) j
    rw [hn]
    exact h2

/-- The constant matrix of a matrix over `K`. -/
noncomputable def constL (X : Matrix κ μ K) : Matrix κ μ (Laur K) := X.map MNSeries.C

/-- **The series with coefficients `x_0, …, x_{k-1}`**: `∑_{j < k} π^j x_j`. -/
noncomputable def truncSeries (k : ℕ) (x : ℕ → Matrix κ μ K) : Matrix κ μ (Laur K) :=
  ∑ j ∈ Finset.range k, piScale (j : ℤ) (constL (x j))

private theorem coeffL_truncSeries (k : ℕ) (x : ℕ → Matrix κ μ K) (a : κ) (b : μ) (n : ℤ) :
    coeffL (truncSeries k x a b) n =
      ∑ j ∈ Finset.range k, if n = j then x j a b else 0 := by
  simp only [truncSeries, Matrix.sum_apply, coeffL_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change coeffL (piPow (j : ℤ) * MNSeries.C (x j a b)) n = _
  rw [coeffL_piPow_mul, coeffL_C]
  by_cases h : n = j
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- The coefficients of `∑_{j < k} π^j x_j`. -/
theorem laurCoeffMat_truncSeries (k : ℕ) (x : ℕ → Matrix κ μ K) (n : ℕ) :
    laurCoeffMat (truncSeries k x) n = if n < k then x n else 0 := by
  refine Matrix.ext fun a b => ?_
  change coeffL (truncSeries k x a b) n = _
  rw [coeffL_truncSeries]
  by_cases hn : n < k
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right (fun h : (n : ℤ) = j => hj (by exact_mod_cast h.symm))]
    · intro h
      exact absurd (Finset.mem_range.mpr hn) h
  · rw [ite_eq_right hn, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [ite_eq_right (by exact_mod_cast (by omega : n ≠ j))]

/-- The series `∑_{j < k} π^j x_j` is integral. -/
theorem isIntMat_truncSeries (k : ℕ) (x : ℕ → Matrix κ μ K) : IsIntMat (truncSeries k x) := by
  intro a b t ht
  rw [coeffL_truncSeries]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

end Coefficients

section Update

variable [Fintype κ]

/-- **From congruences over `K((π))` to linear systems over `K`.** Let `Sys`, `Rhs`, `Rdo` be
integral, suppose that `Sys x ≡ Rhs (mod π^k)` has an integral solution and that every integral
solution satisfies `Rdo x ≡ Ans (mod π^k)`. Let `sC`, `rC`, `dC` agree with the coefficients of
`Sys`, `Rhs`, `Rdo` below `k`. Then the coefficient system `IsTruncSol k sC rC` over `K` has a
solution, and every solution `x_0, …, x_{k-1}` gives the coefficients of `Ans` below `k` as
`∑_{j ≤ n} dC_{n-j} x_j`. -/
theorem trunc_update {k : ℕ} {Sys : Matrix ι κ (Laur K)} {Rhs : Matrix ι μ (Laur K)}
    {Rdo : Matrix ν κ (Laur K)} {Ans : Matrix ν μ (Laur K)} (hS : IsIntMat Sys)
    (hR : IsIntMat Rhs) (hD : IsIntMat Rdo)
    (hex : ∃ x : Matrix κ μ (Laur K), IsIntMat x ∧ ModPi k (Sys * x) Rhs)
    (hall : ∀ x : Matrix κ μ (Laur K), IsIntMat x → ModPi k (Sys * x) Rhs →
      ModPi k (Rdo * x) Ans)
    {sC : ℕ → Matrix ι κ K} {rC : ℕ → Matrix ι μ K} {dC : ℕ → Matrix ν κ K}
    (hsC : ∀ n < k, sC n = laurCoeffMat Sys n) (hrC : ∀ n < k, rC n = laurCoeffMat Rhs n)
    (hdC : ∀ n < k, dC n = laurCoeffMat Rdo n) :
    (∃ xs : ℕ → Matrix κ μ K, IsTruncSol k sC rC xs) ∧
      ∀ xs : ℕ → Matrix κ μ K, IsTruncSol k sC rC xs →
        ∀ n < k, truncConv dC xs n = laurCoeffMat Ans n := by
  refine ⟨?_, fun xs hxs n hn => ?_⟩
  · obtain ⟨x, hx, hc⟩ := hex
    refine ⟨fun j => laurCoeffMat x j, fun n hn => ?_⟩
    rw [hrC n hn, ← coeff_eq_of_modPi hc (by exact_mod_cast hn), laurCoeffMat_mul_conv hS hx]
    exact truncConv_congr (fun j hj => hsC j (by omega)) fun _ _ => rfl
  · let x := truncSeries k xs
    have hx : IsIntMat x := isIntMat_truncSeries k xs
    have hxc : ∀ j < k, laurCoeffMat x j = xs j := fun j hj => by
      rw [laurCoeffMat_truncSeries, ite_eq_left hj]
    have hc : ModPi k (Sys * x) Rhs := modPi_of_coeff (isIntMat_mul hS hx) hR fun n hn => by
      rw [laurCoeffMat_mul_conv hS hx, ← hrC n hn, ← hxs n hn]
      exact truncConv_congr (fun j hj => (hsC j (by omega)).symm)
        fun j hj => hxc j (by omega)
    rw [← coeff_eq_of_modPi (hall x hx hc) (by exact_mod_cast hn), laurCoeffMat_mul_conv hD hx]
    exact truncConv_congr (fun j hj => hdC j (by omega)) fun j hj => (hxc j (by omega)).symm

end Update

section Tables

/-- **A truncated table**: the stored minimum entry order `d` and a list of coefficient
matrices over `K`, the coefficients of `π^d, π^{d+1}, …` of a block. -/
structure PTable (K : Type*) (ι : Type*) where
  /-- The stored minimum entry order `d`. -/
  ord : ℤ
  /-- The coefficient matrices of `π^d, π^{d+1}, …`, in this order. -/
  coeffs : List (Matrix ι ι K)

/-- Coefficient `j` of a table: the coefficient of `π^{d+j}` (zero beyond the list). -/
def PTable.coeff (T : PTable K ι) (j : ℕ) : Matrix ι ι K := T.coeffs.getD j 0

/-- **A table of `M` with `k` coefficients**: `d` is the minimum entry order of `M` and the list
holds the `k` matrices `π^{-d} M mod π^k` of (8.36). -/
def IsTable [Fintype ι] (k : ℕ) (T : PTable K ι) (M : Matrix ι ι (Laur K)) : Prop :=
  T.coeffs.length = k ∧ minOrd M = (T.ord : WithTop ℤ) ∧
    ∀ j < k, T.coeff j = laurCoeffMat M (T.ord + j)

variable [Fintype ι] [Fintype κ]

/-- **The least exponent `n < k` with a nonzero coefficient `G_n`**, or `k` if there is none. -/
def firstNz [DecidableEq K] (G : ℕ → Matrix ι κ K) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if firstNz G k < k then firstNz G k else if G k = 0 then k + 1 else k

/-- `firstNz G k ≤ k`, the coefficients below it vanish, and it is nonzero when below `k`. -/
theorem firstNz_spec [DecidableEq K] (G : ℕ → Matrix ι κ K) (k : ℕ) :
    firstNz G k ≤ k ∧ (∀ n < firstNz G k, G n = 0) ∧ (firstNz G k < k → G (firstNz G k) ≠ 0) := by
  induction k with
  | zero =>
    exact ⟨le_rfl, fun n hn => absurd hn (Nat.not_lt_zero _), fun h => absurd h (lt_irrefl _)⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [firstNz]
    by_cases hk : firstNz G k < k
    · rw [ite_eq_left hk]
      exact ⟨by omega, h2, fun _ => h3 hk⟩
    · rw [ite_eq_right hk]
      have hk' : firstNz G k = k := by omega
      by_cases hG : G k = 0
      · rw [ite_eq_left hG]
        refine ⟨le_rfl, fun n hn => ?_, fun h => absurd h (lt_irrefl _)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | hn
        · exact h2 n (by omega)
        · rw [hn]; exact hG
      · rw [ite_eq_right hG]
        exact ⟨by omega, fun n hn => h2 n (by omega), fun _ => hG⟩

/-- `firstNz` finds the least nonzero coefficient below `k`. -/
theorem firstNz_eq [DecidableEq K] {G : ℕ → Matrix ι κ K} {k e : ℕ} (he : e < k) (hG : G e ≠ 0)
    (hlow : ∀ n < e, G n = 0) : firstNz G k = e := by
  obtain ⟨h1, h2, h3⟩ := firstNz_spec G k
  rcases lt_trichotomy (firstNz G k) e with h | h | h
  · exact absurd (hlow _ h) (h3 (by omega))
  · exact h
  · exact absurd (h2 e h) hG

/-- **The updated table** (last paragraph of the proof of Proposition 8.35): from the
coefficients `G_n` of `π^{-c} M'` (`n < k`), the order `c + e` with `e` the least exponent of a
nonzero coefficient, and the `k - 3b` coefficients `G_e, G_{e+1}, …`. -/
def finishTable [DecidableEq K] (G : ℕ → Matrix ι ι K) (k b : ℕ) (c : ℤ) : PTable K ι :=
  ⟨c + firstNz G k, List.ofFn fun j : Fin (k - 3 * b) => G (firstNz G k + j)⟩

omit [Fintype κ] in
/-- Coefficients below the minimum entry order vanish. -/
theorem laurCoeffMat_lt_minOrd {M : Matrix ι ι (Laur K)} {d : ℤ} (h : minOrd M = d) {n : ℤ}
    (hn : n < d) : laurCoeffMat M n = 0 := by
  refine Matrix.ext fun x y => ?_
  have h1 := (scaled_of_minOrd h).1 x y (n - d) (by omega)
  rw [Matrix.smul_apply, smul_eq_mul, coeffL_piPow_mul, sub_neg_eq_add, sub_add_cancel] at h1
  exact h1

omit [Fintype κ] in
/-- The coefficient at the minimum entry order is nonzero. -/
theorem laurCoeffMat_minOrd_ne {M : Matrix ι ι (Laur K)} {d : ℤ} (h : minOrd M = d) :
    laurCoeffMat M d ≠ 0 := by
  intro h0
  apply (scaled_of_minOrd h).2
  refine Matrix.ext fun x y => ?_
  change coeffL (piPow (-d) * M x y) 0 = 0
  rw [coeffL_piPow_mul, zero_sub, neg_neg]
  exact congrFun (congrFun h0 x) y

omit [Fintype κ] in
/-- **The last paragraph of the proof of Proposition 8.35.** Let `M'` have minimum entry order
`d'` with `c + b ≤ d' ≤ c + 3b < c + k`, and let `G_n` be the coefficient of `π^{n+c}` in `M'`
for `n < k` (the coefficients of (8.37) for `c = d + ε_0 - 2b`). Then `finishTable G k b c`
is a table of `M'` with `k - 3b` coefficients, and its stored order is `d'`. -/
theorem isTable_finish [DecidableEq K] {M : Matrix ι ι (Laur K)} {d c : ℤ} (hM : minOrd M = d)
    {k b : ℕ} (hk : 3 * b < k) (hlo : c + b ≤ d) (hhi : d ≤ c + 3 * b) {G : ℕ → Matrix ι ι K}
    (hG : ∀ n < k, G n = laurCoeffMat M (n + c)) :
    IsTable (k - 3 * b) (finishTable G k b c) M ∧ (finishTable G k b c).ord = d := by
  have he : firstNz G k = (d - c).toNat := by
    refine firstNz_eq (by omega) ?_ fun n hn => ?_
    · rw [hG _ (by omega), show (((d - c).toNat : ℕ) : ℤ) + c = d by omega]
      exact laurCoeffMat_minOrd_ne hM
    · rw [hG _ (by omega)]
      exact laurCoeffMat_lt_minOrd hM (by omega)
  have hord : (finishTable G k b c).ord = d := by
    change c + (firstNz G k : ℤ) = d
    rw [he]
    omega
  refine ⟨⟨List.length_ofFn, by rw [hord]; exact hM, fun j hj => ?_⟩, hord⟩
  rw [hord, PTable.coeff]
  change (List.ofFn fun j : Fin (k - 3 * b) => G (firstNz G k + j)).getD j 0 = _
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn,
    hG _ (by omega), he]
  congr 1
  push_cast
  omega

end Tables

end Counting.ProbePair
