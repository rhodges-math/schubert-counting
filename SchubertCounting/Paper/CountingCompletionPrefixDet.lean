module

public import SchubertCounting.Paper.CountingCompletionGenSelect
public import SchubertCounting.Paper.CountingRankOrdProd
public import SchubertCounting.Paper.CountingRankOrdExist

/-!
# Prefix determinants

For `I = {1, …, i}` the square `G_{I,I}` has determinant order `∑_{j ≤ i} d_j`, by lower
triangularity of `L°D_0`. Bordering the system by these input columns and output rows makes its
Schur complement `G_{I,I}` up to sign, and every nonzero term in either determinant has order
between `-ℓPM` and `ℓPM`.

* `isOrdDet_lowerTri`: a lower triangular square with diagonal `π^{μ_i}` has `orddet = ∑ μ_i`.
* `SuppIn B x`: every exponent in the support of a Laurent series `x` has absolute value `≤ B`;
  the bounds are kept by sums (`SuppIn.add`, `suppIn_sum`) and add under products (`SuppIn.mul`,
  `suppIn_prod`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

section OrdDet

variable {D : Type*} [DivisionRing D]

/-- **Triangular squares**: a lower triangular `T` with diagonal `π^{μ_i}` has
`orddet T = ∑ μ_i`. -/
theorem isOrdDet_lowerTri : ∀ {n : ℕ} (T : Matrix (Fin n) (Fin n) (Laur D)) (μ : Fin n → ℤ),
    (∀ i j, i < j → T i j = 0) → (∀ i, T i i = piPow (μ i)) → IsOrdDet T (∑ i, μ i)
  | 0, T, μ, _, _ => ⟨1, 1, μ, isIntUnit_one, isIntUnit_one, Matrix.ext fun p => p.elim0,
      rfl⟩
  | n + 1, T, μ, hT, hd => by
    set A : Matrix (Fin n) (Fin n) (Laur D) := T.submatrix Fin.castSucc Fin.castSucc
    have hA : IsOrdDet A (∑ i, μ (Fin.castSucc i)) :=
      isOrdDet_lowerTri A _ (fun i j h => hT _ _ (Fin.castSucc_lt_castSucc_iff.2 h))
        (fun i => hd _)
    have hB : IsOrdDet (diagonal fun _ : Fin 1 => (piPow (μ (Fin.last n)) : Laur D))
        (μ (Fin.last n)) := by
      simpa using isOrdDet_diagonal (D := D) fun _ : Fin 1 => μ (Fin.last n)
    obtain ⟨u, hu⟩ := hA.isUnit
    set C : Matrix (Fin 1) (Fin n) (Laur D) := Matrix.of fun _ q => T (Fin.last n) q.castSucc
    have hinv : ((u⁻¹ : (Matrix (Fin n) (Fin n) (Laur D))ˣ) : Matrix (Fin n) (Fin n) (Laur D)) *
        A = 1 := by rw [← hu]; exact Units.inv_mul u
    have key := ((isOrdDet_lower (C * ((u⁻¹ : (Matrix (Fin n) (Fin n) (Laur D))ˣ) :
      Matrix (Fin n) (Fin n) (Laur D)))).mul (IsOrdDet.fromBlocks_diag hA hB)).submatrix
      finSumFinEquiv.symm
    rw [zero_add, ← Fin.sum_univ_castSucc] at key
    convert key using 1
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add,
      Matrix.mul_assoc, hinv, Matrix.mul_one]
    refine Matrix.ext fun p q => ?_
    refine Fin.lastCases ?_ (fun p => ?_) p <;> refine Fin.lastCases ?_ (fun q => ?_) q
    · simp [hd, finSumFinEquiv_symm_last]
    · simp [C, finSumFinEquiv_symm_last]
    · simp only [submatrix_apply, finSumFinEquiv_symm_last]
      have : (Fin.castSucc p) < Fin.last n := Fin.castSucc_lt_last p
      simp [hT _ _ this]
    · simp [A]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

end OrdDet

section Supp

variable {F : Type*} [Field F]

/-- Every exponent in the support of `x` has absolute value at most `B`. -/
def SuppIn (B : ℕ) (x : LaurentSeries F) : Prop :=
  ∀ n, x.coeff n ≠ 0 → |n| ≤ B

/-- Zero has empty support. -/
theorem suppIn_zero (B : ℕ) : SuppIn B (0 : LaurentSeries F) := fun _ h => absurd rfl h

/-- Support bounds of sums. -/
theorem SuppIn.add {B : ℕ} {x y : LaurentSeries F} (hx : SuppIn B x) (hy : SuppIn B y) :
    SuppIn B (x + y) := fun n hn => by
  rw [HahnSeries.coeff_add] at hn
  by_cases h : x.coeff n = 0
  · rw [h, zero_add] at hn
    exact hy n hn
  · exact hx n h

/-- Support bounds of finite sums. -/
theorem suppIn_sum {ι : Type*} (s : Finset ι) {B : ℕ} {x : ι → LaurentSeries F}
    (h : ∀ i ∈ s, SuppIn B (x i)) : SuppIn B (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact suppIn_zero B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Support bounds of products add. -/
theorem SuppIn.mul {B B' : ℕ} {x y : LaurentSeries F} (hx : SuppIn B x) (hy : SuppIn B' y) :
    SuppIn (B + B') (x * y) := fun n hn => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (HahnSeries.support_mul_subset hn)
  have := hx a ha
  have := hy b hb
  push_cast
  exact (abs_add_le a b).trans (by omega)

/-- Support bounds of finite products. -/
theorem suppIn_prod {ι : Type*} (s : Finset ι) {B : ℕ} {x : ι → LaurentSeries F}
    (h : ∀ i ∈ s, SuppIn B (x i)) : SuppIn (s.card * B) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    simp only [Finset.prod_empty, HahnSeries.coeff_one] at hn
    split_ifs at hn with e
    · simp [e]
    · exact absurd rfl hn
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Support bounds of integer multiples. -/
theorem SuppIn.zsmul {B : ℕ} {x : LaurentSeries F} (hx : SuppIn B x) (z : ℤ) :
    SuppIn B (z • x) := fun n hn => hx n fun h => hn (by rw [HahnSeries.coeff_smul, h, smul_zero])

end Supp

end Counting
