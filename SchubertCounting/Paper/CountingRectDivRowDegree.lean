import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Determinants of polynomial matrices with bounded row degrees

Facts about determinants over `k[x]` used in the proof of Lemma 7.8.

* If every entry in row `p` of `N` has degree at most `e p`, then `det N` has degree at most
  `∑ₚ e p`, and its coefficient of `x^{∑ₚ e p}` is the determinant of the matrix of row leading
  coefficients (`rectDiv_det_rowDegree`).
* If the rows in a set `P` of `N(x)` vanish at `α`, then `(x - α)^{|P|}` divides `det N`
  (`rectDiv_rows_dvd_det`).
* If `(x - αᵢ)^{nᵢ}` divides a nonzero polynomial for pairwise distinct `αᵢ`, then
  `∑ᵢ nᵢ` is at most its degree (`rectDiv_sum_mult_le`).
-/

namespace Counting

open Polynomial Matrix Equiv

variable {R : Type*} [CommRing R]

/-- The coefficient of `x^{∑ eᵢ}` in a product of polynomials of degrees at most `eᵢ` is the
product of their coefficients of `x^{eᵢ}`. -/
theorem rectDiv_coeff_prod {ι : Type*} (s : Finset ι) (f : ι → R[X]) (e : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ e i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (f i).coeff (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (f i).natDegree ≤ e i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨h1, h2⟩ := ih hs
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨(natDegree_mul_le).trans (Nat.add_le_add hfa h1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hfa h1, h2]

/-- If every entry in row `p` of `N` has degree at most `e p`, then `det N` has degree at most
`∑ₚ e p`, and its coefficient of `x^{∑ₚ e p}` is the determinant of the matrix
`(N_{pq})_{e p}` of row leading coefficients. -/
theorem rectDiv_det_rowDegree {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι R[X])
    (e : ι → ℕ) (hN : ∀ p q, (N p q).natDegree ≤ e p) :
    N.det.natDegree ≤ ∑ p, e p ∧
      N.det.coeff (∑ p, e p) = (Matrix.of fun p q => (N p q).coeff (e p)).det := by
  have hterm (σ : Perm ι) : (∏ i, N (σ i) i).natDegree ≤ ∑ p, e p ∧
      (∏ i, N (σ i) i).coeff (∑ p, e p) = ∏ i, (N (σ i) i).coeff (e (σ i)) := by
    have hsum : ∑ i, e (σ i) = ∑ p, e p := Equiv.sum_comp σ e
    rw [← hsum]
    exact rectDiv_coeff_prod Finset.univ (fun i => N (σ i) i) (fun i => e (σ i))
      fun i _ => hN (σ i) i
  rw [det_apply', det_apply']
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_, ?_⟩
  · refine (natDegree_mul_le).trans ?_
    rw [natDegree_intCast, Nat.zero_add]
    exact (hterm σ).1
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [coeff_intCast_mul, (hterm σ).2]
    simp only [Matrix.of_apply]

/-- If the rows of `N` indexed by `P` vanish at `α`, then `(x - α)^{|P|}` divides `det N`. -/
theorem rectDiv_rows_dvd_det {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι R[X])
    (P : Finset ι) (α : R) (hN : ∀ p ∈ P, ∀ q, (N p q).eval α = 0) :
    (X - C α) ^ P.card ∣ N.det := by
  classical
  have hdvd (p : ι) (hp : p ∈ P) (q : ι) : X - C α ∣ N p q := dvd_iff_isRoot.mpr (hN p hp q)
  let Q : ι → ι → R[X] := fun p q =>
    if hp : p ∈ P then Classical.choose (hdvd p hp q) else N p q
  have hQ : N = Matrix.diagonal (fun p => if p ∈ P then X - C α else 1) * Matrix.of Q := by
    ext p q : 1
    rw [Matrix.diagonal_mul, Matrix.of_apply]
    by_cases hp : p ∈ P
    · simp only [hp, ite_true, dite_true, Q]
      exact Classical.choose_spec (hdvd p hp q)
    · simp only [hp, ite_false, dite_false, one_mul, Q]
  rw [hQ, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]
  exact dvd_mul_right _ _

/-- If `(x - αᵢ)^{nᵢ}` divides a nonzero polynomial `f` for pairwise distinct `αᵢ`, then
`∑ᵢ nᵢ ≤ deg f`. -/
theorem rectDiv_sum_mult_le {K : Type*} [Field K] {ι : Type*} [Fintype ι] (f : K[X])
    (hf : f ≠ 0) (α : ι → K) (hα : Function.Injective α) (n : ι → ℕ)
    (hdvd : ∀ i, (X - C (α i)) ^ n i ∣ f) : ∑ i, n i ≤ f.natDegree := by
  classical
  have hprod : ∏ i, (X - C (α i)) ^ n i ∣ f := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun i _ => hdvd i
    exact (pairwise_coprime_X_sub_C hα hij).pow
  have hdeg := natDegree_le_of_dvd hprod hf
  rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C (α i)).pow (n i)] at hdeg
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using hdeg

end Counting
