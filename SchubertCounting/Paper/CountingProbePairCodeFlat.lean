module

public import SchubertCounting.Paper.CountingProbePairUpdateTrunc
public import SchubertCounting.Paper.CountingJoinCongruenceMatrixCode

/-!
# Flattened coefficient systems (proof of Proposition 8.35)

Equating the coefficients of `1, π, …, π^{k-1}` in a congruence `S x ≡ r (mod π^k)` gives a
block lower triangular linear system over `K` in the unknowns `x_t (j, c)`, `t < k`. Its matrix
has the entry `S_{t-t'} (i, j)` at row `(i, t)` and column `(j, t')` for `t' ≤ t`. This module
relates the flattened system, solved over `Fin N` by Gauss–Jordan elimination, to the coefficient
systems `IsTruncSol` and the convolutions `truncConv` of the update.

* `flatSol`: the coefficients `x_t` read from a flat solution.
* `flat_mul`: a flat matrix times a flat solution is the convolution of the coefficients.
* `flatSol_solves`: **the Gauss–Jordan solution solves the coefficient system** whenever some
  solution exists.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix FixedJoin

variable {K : Type} [Field K] {α ι κ μ : Type*} [Fintype κ]

/-- **The coefficients read from a flat solution** `X`: coefficient `t < k` of `x` at `(j, c)`
is the entry of `X` at the row of `(j, t)` and the column of `c`, and zero for `t ≥ k`. -/
def flatSol {N n k : ℕ} (e2 : Fin N ≃ κ × Fin k) (e3 : Fin n ≃ μ)
    (X : Matrix (Fin N) (Fin n) K) : ℕ → Matrix κ μ K :=
  fun t => Matrix.of fun j c => if h : t < k then X (e2.symm (j, ⟨t, h⟩)) (e3.symm c) else 0

omit [Fintype κ] in
private theorem sum_fin_filter (k t : ℕ) (f : ℕ → K) :
    ∑ t' : Fin k, (if t'.val ≤ t then f t'.val else 0) =
      ∑ l ∈ Finset.range (t + 1), (if l < k then f l else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ t then f l else 0), ← Finset.sum_filter,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **A flat matrix times a flat solution** is the convolution of the coefficients: if the
entry of `A` at row `u` and column `v` is `S_{t_u - t'_v} (i_u, j_v)` for `t'_v ≤ t_u`, then the
entry of `A X` at `(u, c)` is coefficient `t_u` of `S x` at `(i_u, c)`. -/
theorem flat_mul {N n k : ℕ} (e2 : Fin N ≃ κ × Fin k) (e3 : Fin n ≃ μ) (S : ℕ → Matrix ι κ K)
    (tt : α → ℕ) (ii : α → ι) (A : Matrix α (Fin N) K)
    (hA : ∀ u v, A u v =
      if ((e2 v).2 : ℕ) ≤ tt u then S (tt u - (e2 v).2) (ii u) (e2 v).1 else 0)
    (X : Matrix (Fin N) (Fin n) K) (u : α) (c : Fin n) :
    (A * X) u c = truncConv S (flatSol e2 e3 X) (tt u) (ii u) (e3 c) := by
  simp only [truncConv, Matrix.sum_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp e2.symm (fun v => A u v * X v c), Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (j : κ) _ => ?_
  have := sum_fin_filter (K := K) k (tt u) fun l =>
    if h : l < k then S (tt u - l) (ii u) j * X (e2.symm (j, ⟨l, h⟩)) c else 0
  convert this using 1
  · refine Finset.sum_congr rfl fun t' _ => ?_
    rw [hA, Equiv.apply_symm_apply]
    split_ifs <;> simp_all
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [flatSol, Matrix.of_apply, Equiv.symm_apply_apply]
    split_ifs <;> simp_all

variable [DecidableEq K]

/-- **The Gauss–Jordan solution solves the coefficient system** whenever some solution exists:
for a flattened system `A X = B` of the congruence `S x ≡ r (mod π^k)` (rows enumerated by
`e1`, unknowns by `e2`, right-hand columns by `e3`), the coefficients read from
`congruenceColumns A B` solve `IsTruncSol k S r`. -/
theorem flatSol_solves {N n k : ℕ} (e1 : Fin N ≃ ι × Fin k) (e2 : Fin N ≃ κ × Fin k)
    (e3 : Fin n ≃ μ) (S : ℕ → Matrix ι κ K) (r : ℕ → Matrix ι μ K)
    (A : Matrix (Fin N) (Fin N) K) (B : Matrix (Fin N) (Fin n) K)
    (hA : ∀ u v, A u v = if ((e2 v).2 : ℕ) ≤ ((e1 u).2 : ℕ) then
      S ((e1 u).2 - (e2 v).2) (e1 u).1 (e2 v).1 else 0)
    (hB : ∀ u c, B u c = r (e1 u).2 (e1 u).1 (e3 c))
    (hx : ∃ x, IsTruncSol k S r x) :
    IsTruncSol k S r (flatSol e2 e3 (congruenceColumns A B)) := by
  obtain ⟨x, hx⟩ := hx
  have hmul := flat_mul (μ := μ) e2 e3 S (fun u => ((e1 u).2 : ℕ)) (fun u => (e1 u).1) A hA
  have hsolv : ∃ X, A * X = B := by
    refine ⟨Matrix.of fun v c => x (e2 v).2 (e2 v).1 (e3 c), Matrix.ext fun u c => ?_⟩
    have hc : truncConv S (flatSol e2 e3 (Matrix.of fun v c => x (e2 v).2 (e2 v).1 (e3 c)))
        (e1 u).2 = truncConv S x (e1 u).2 := by
      refine truncConv_congr (fun _ _ => rfl) fun l hl => ?_
      ext j c'
      have hl' : l < k := lt_of_le_of_lt hl (e1 u).2.isLt
      simp [flatSol, hl']
    rw [hmul, hB, ← hx _ (e1 u).2.isLt, hc]
  have hX := congruenceColumns_solves A B hsolv
  intro t ht
  ext i c
  have := hmul (congruenceColumns A B) (e1.symm (i, ⟨t, ht⟩)) (e3.symm c)
  rw [hX, hB] at this
  simpa using this.symm

end Counting.ProbePair
