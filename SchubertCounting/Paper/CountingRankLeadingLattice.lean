module

public import SchubertCounting.Paper.CountingRankFiniteDet
public import SchubertCounting.Paper.CountingRankOrdProd
public import SchubertCounting.Paper.CountingRankOptBound

/-!
# Changes of basis and their evaluations (for the leading-data test)

Tools for the proof of the leading-data test in the bases `G_V`, `G_R`:
* `Counting.exists_inv_mem`: an invertible square over `D((π))` with entries in a division subring
  `S ∋ π` has its inverse over `S` (Gaussian elimination inside `S`);
* `Counting.latOf_mul`, `Counting.col_mem_latOf`, `Counting.isIntMat_of_cols`: lattices and
  columns.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Inv

variable {D : Type*} [DivisionRing D] {n : Type*} [Fintype n] [DecidableEq n]

/-- Products of matrices with entries in a division subring. -/
theorem mul_mem_sub {S : Subfield (Laur D)} {l m p : Type*} [Fintype m] {A : Matrix l m (Laur D)}
    {B : Matrix m p (Laur D)} (hA : ∀ i j, A i j ∈ S) (hB : ∀ i j, B i j ∈ S) (i : l) (j : p) :
    (A * B) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact sum_mem fun c _ => S.mul_mem (hA i c) (hB c j)

/-- **Inverses inside `S`.** -/
theorem exists_inv_mem {S : Subfield (Laur D)} (hπ : piPow 1 ∈ S) {M : Matrix n n (Laur D)}
    (hM : IsUnit M) (hS : ∀ i j, M i j ∈ S) :
    ∃ M' : Matrix n n (Laur D), (∀ i j, M' i j ∈ S) ∧ M * M' = 1 ∧ M' * M = 1 := by
  obtain ⟨P, Q, μ, ⟨-, hPS, P', -, hP'S, hP1, hP2⟩, ⟨-, hQS, Q', -, hQ'S, hQ1, hQ2⟩, h⟩ :=
    exists_orddet_mem hπ hM hS
  have hd : ∀ ν ν' : n → ℤ, (∀ i, ν i + ν' i = 0) →
      diagonal (fun i => (piPow (ν i) : Laur D)) * diagonal (fun i => piPow (ν' i)) = 1 := by
    intro ν ν' hν
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [piPow_mul, hν i, piPow_zero]
  have hdS : ∀ i j, (diagonal fun i => (piPow (-μ i) : Laur D)) i j ∈ S := fun i j => by
    rw [Matrix.diagonal_apply]
    split_ifs
    exacts [piPow_mem hπ _, S.zero_mem]
  refine ⟨Q' * diagonal (fun i => piPow (-μ i)) * P', mul_mem_sub (mul_mem_sub hQ'S hdS) hP'S,
    ?_, ?_⟩
  · rw [h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Q', hQ1, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      hd μ (fun i => -μ i) (fun i => add_neg_cancel _), Matrix.one_mul, hP1]
  · rw [h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P' P, hP2, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      hd (fun i => -μ i) μ (fun i => neg_add_cancel _), Matrix.one_mul, hQ2]

omit [DecidableEq n] in
/-- The image of `latOf G` under `H` is `latOf (H G)`. -/
theorem latOf_mul (H G : Matrix n n (Laur D)) :
    (fun x => H *ᵥ x) '' latOf G = latOf (H * G) := by
  ext x
  constructor
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, by simp only [Matrix.mulVec_mulVec]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨G *ᵥ v, ⟨v, hv, rfl⟩, by simp only [Matrix.mulVec_mulVec]⟩

/-- The columns of `G` lie in `latOf G`. -/
theorem col_mem_latOf {m : Type*} (G : Matrix m n (Laur D)) (j : n) :
    G *ᵥ Pi.single j 1 ∈ latOf G :=
  ⟨Pi.single j 1, isIntL_single_one j, rfl⟩

/-- A matrix whose columns are integral is integral. -/
theorem isIntMat_of_cols {m : Type*} {A : Matrix m n (Laur D)}
    (h : ∀ j i, IsIntL ((A *ᵥ Pi.single j 1) i)) : IsIntMat A := fun i j => by
  have := h j i
  rw [Matrix.mulVec_single_one] at this
  exact this

end Inv

section Dom

variable {k : Type} [Field k] {r : ℕ}

variable {K : Type} [Field K] [Algebra k K] {ℓ : ℕ} {W : Fin r → Matrix (Fin ℓ) (Fin ℓ) K}

end Dom

end Counting
