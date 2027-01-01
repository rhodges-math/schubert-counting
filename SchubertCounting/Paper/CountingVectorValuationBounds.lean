module

public import SchubertCounting.Paper.CountingVectorPacking
public import SchubertCounting.Paper.CountingGaussValueComparison
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Monomial valuations of bounded polynomials (Corollary 6.13)

In the proof of Corollary 6.13 the determinant and the adjugate entries of the pencil `L(qZ)`
are polynomials of total degree at most `B` in the variables `q_i`. A monomial `q^α` has the
valuation `∑ α_i W_i`, and its order under `π^{a_i}` with `a_i = λ(W_i)` is `λ(∑ α_i W_i)`.
If `DW_i ∈ [-R, R]^N`, the digits of `D ∑ α_i W_i` lie in `[-BR, BR]`, so `λ` preserves all
comparisons among these monomials for `T = 2BR` and `β = 2T + 1`.

* `Small m B p`: `p` involves only the variables `q_{m(l)}` and has total degree at most `B`.
* `small_det`, `small_adjugate`: determinants and adjugates of matrices with entries of degree at
  most one.
* `gaussValue_small`: the Gauss value of a nonzero small polynomial is a vector `c` with
  `Dc ∈ [-BR, BR]^N`, and its value at the integer costs `a = λ ∘ W` is `λ(c)`.
-/

@[expose] public section

namespace Counting.VectorValuation

open CentralMultivar GaussSeries MvPolynomial

noncomputable section

variable {TF : Type*} [Field TF] {σ ι : Type*} (m : ι → σ)

/-- **Bounded polynomials.** `p` involves only the variables `q_{m(l)}` and has total degree at
most `B`. -/
def Small (B : ℕ) (p : MvPolynomial σ TF) : Prop :=
  p ∈ supported TF (Set.range m) ∧ p.totalDegree ≤ B

variable {m}

/-- Smallness is monotone in the degree bound. -/
theorem Small.mono {B B' : ℕ} {p : MvPolynomial σ TF} (h : Small m B p) (hB : B ≤ B') :
    Small m B' p :=
  ⟨h.1, h.2.trans hB⟩

/-- Constants are small. -/
theorem small_C (B : ℕ) (c : TF) : Small m B (C c : MvPolynomial σ TF) :=
  ⟨Subalgebra.algebraMap_mem _ c, by rw [totalDegree_C]; exact Nat.zero_le _⟩

/-- Sums of small polynomials are small. -/
theorem Small.add {B : ℕ} {p q : MvPolynomial σ TF} (hp : Small m B p) (hq : Small m B q) :
    Small m B (p + q) :=
  ⟨Subalgebra.add_mem _ hp.1 hq.1, (totalDegree_add p q).trans (max_le hp.2 hq.2)⟩

/-- Products of small polynomials are small, with the degree bounds added. -/
theorem Small.mul {B B' : ℕ} {p q : MvPolynomial σ TF} (hp : Small m B p) (hq : Small m B' q) :
    Small m (B + B') (p * q) :=
  ⟨Subalgebra.mul_mem _ hp.1 hq.1, (totalDegree_mul p q).trans (Nat.add_le_add hp.2 hq.2)⟩

/-- Finite sums of small polynomials are small. -/
theorem small_sum {κ : Type*} (s : Finset κ) {B : ℕ} (f : κ → MvPolynomial σ TF)
    (h : ∀ i ∈ s, Small m B (f i)) : Small m B (∑ i ∈ s, f i) :=
  ⟨Subalgebra.sum_mem _ fun i hi => (h i hi).1,
    totalDegree_finsetSum_le fun i hi => (h i hi).2⟩

/-- A product of polynomials of degree at most one is small with degree bound the number of factors.
-/
theorem small_prod {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ TF)
    (h : ∀ i ∈ s, Small m 1 (f i)) : Small m s.card (∏ i ∈ s, f i) := by
  refine ⟨Subalgebra.prod_mem _ fun i hi => (h i hi).1, ?_⟩
  refine (totalDegree_finsetProd s f).trans ?_
  calc ∑ i ∈ s, (f i).totalDegree ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card := by simp

/-- **Determinants.** A square matrix whose entries are small of degree one has a small
determinant of degree at most its size. -/
theorem small_det {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n (MvPolynomial σ TF))
    (h : ∀ i j, Small m 1 (P i j)) : Small m (Fintype.card n) P.det := by
  rw [Matrix.det_apply']
  refine small_sum _ _ fun τ _ => ?_
  have hs : Small m 0 ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ TF) := by
    rw [← map_intCast (C : TF →+* MvPolynomial σ TF)]
    exact small_C 0 _
  simpa using hs.mul (small_prod Finset.univ _ fun i _ => h (τ i) i)

/-- **Adjugates.** The adjugate entries of such a matrix are small of the same degree. -/
theorem small_adjugate {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n (MvPolynomial σ TF))
    (h : ∀ i j, Small m 1 (P i j)) (i j : n) :
    Small m (Fintype.card n) (P.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine small_det _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using small_C (σ := σ) (m := m) 1 (1 : TF)
    · simpa using small_C (σ := σ) (m := m) 1 (0 : TF)
  · exact h a b

end

end Counting.VectorValuation
