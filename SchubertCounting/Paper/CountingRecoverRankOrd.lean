module

public import SchubertCounting.Paper.CountingRecoverRank
public import SchubertCounting.Paper.CountingRankOrdAdd

/-!
# Laurent polynomial matrices and their truncations

* `Counting.laurCommRing K`: for a field `K`, the series `K((π))` (`Counting.Laur K`, the same
  construction as `𝔻((π))`) form a commutative ring; `Counting.detL` is the ordinary determinant
  over it, and `Counting.coeffL_detL_lt`: if `orddet M = e` then `det M` has no terms below `π^e`.
* `Counting.rightRank_eq_rank`: over a field the right rank is the ordinary rank.
* `Counting.lauOf d₀ T C`: the matrix `π^{d₀} ∑_{t < T} π^t C_t` over `E((π))`;
  `Counting.toepMat N T C`: the block lower triangular Toeplitz matrix of the `C_t` modulo `π^N`,
  which is the truncation of `lauOf 0 T C` and commutes with evaluations and flattening.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Comm

variable {K : Type*} [Field K]

/-- For a field `K`, multiplication in `K((π))` is commutative. -/
theorem laur_mul_comm (x y : Laur K) : x * y = y * x :=
  laur_ext fun a => by
    rw [coeffL_mul, coeffL_mul']
    exact finsum_congr fun b => mul_comm _ _

variable (K) in
/-- `K((π))` as a commutative ring. -/
noncomputable abbrev laurCommRing : CommRing (Laur K) :=
  { (inferInstance : Ring (Laur K)) with mul_comm := laur_mul_comm }

/-- The ordinary determinant of a square over `K((π))`. -/
noncomputable def detL {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (Laur K)) :
    Laur K :=
  @Matrix.det n _ _ _ (laurCommRing K) M

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of an integral square is integral. -/
theorem isIntL_detL {M : Matrix n n (Laur K)} (hM : IsIntMat M) : IsIntL (detL M) := by
  let _ : CommRing (Laur K) := laurCommRing K
  have hprod : ∀ σ : Equiv.Perm n, IsIntL (∏ i, M (σ i) i) := fun σ =>
    Finset.prod_induction _ IsIntL (fun _ _ ha hb => isIntL_mul ha hb) isIntL_one
      fun i _ => hM _ _
  unfold detL
  rw [Matrix.det_apply]
  refine isIntL_sum _ fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rw [one_smul]
    exact hprod σ
  · rw [Units.neg_smul, one_smul]
    exact isIntL_neg (hprod σ)

/-- Products of powers of `π`. -/
theorem prod_piPow (μ : n → ℤ) :
    @Finset.prod n (Laur K) (laurCommRing K).toCommMonoid Finset.univ (fun i => piPow (μ i)) =
      piPow (∑ i, μ i) := by
  let _ : CommRing (Laur K) := laurCommRing K
  classical
  have : ∀ s : Finset n, ∏ i ∈ s, (piPow (μ i) : Laur K) = piPow (∑ i ∈ s, μ i) := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, piPow_mul]
  exact this _

/-- If `orddet M = e`, the ordinary determinant of `M` has no terms below `π^e`. -/
theorem coeffL_detL_lt {M : Matrix n n (Laur K)} {e : ℤ} (h : IsOrdDet M e) {j : ℤ}
    (hj : j < e) : coeffL (detL M) j = 0 := by
  let _ : CommRing (Laur K) := laurCommRing K
  obtain ⟨P, Q, μ, hP, hQ, rfl, rfl⟩ := h
  have hd : detL (P * diagonal (fun i => (piPow (μ i) : Laur K)) * Q) =
      piPow (∑ i, μ i) * (detL P * detL Q) := by
    unfold detL
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, prod_piPow]
    ring
  rw [hd, coeffL_piPow_mul]
  exact isIntL_mul (isIntL_detL hP.1) (isIntL_detL hQ.1) _ (by omega)

/-- A nonzero determinant makes the square invertible. -/
theorem isUnit_of_detL_ne {M : Matrix n n (Laur K)} (h : detL M ≠ 0) : IsUnit M := by
  let _ : CommRing (Laur K) := laurCommRing K
  unfold detL at h
  exact (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h)

/-- Over a field the right rank is the ordinary rank. -/
theorem rightRank_eq_rank {m p : Type*} [Fintype p] (A : Matrix m p K) :
    rightRank A = A.rank := by
  have hmem : ∀ v : m → K,
      v ∈ LinearMap.range (mulVecRight A) ↔ v ∈ LinearMap.range A.mulVecLin := fun v => by
    simp [mulVecRight_apply]
  let j : LinearMap.range (mulVecRight A) ≃+ LinearMap.range A.mulVecLin :=
    { toFun := fun v => ⟨v.1, (hmem _).1 v.2⟩
      invFun := fun v => ⟨v.1, (hmem _).2 v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hr := rank_eq_of_equiv_equiv (R := Kᵐᵒᵖ) (R' := K) MulOpposite.unop j
    MulOpposite.unop_bijective fun c v => Subtype.ext (funext fun i => by
      simp only [j, AddEquiv.coe_mk, Equiv.coe_fn_mk, Submodule.coe_smul, Pi.smul_apply,
        MulOpposite.smul_eq_mul_unop, smul_eq_mul]
      exact mul_comm _ _)
  rw [rightRank, ← Matrix.finrank_range_mulVecLin, finrank, finrank, hr]

end Comm

section Toep

variable {m : Type*}

/-- The matrix `π^{d₀} ∑_{t < T} π^t C_t` over `E((π))`. -/
noncomputable def lauOf {E : Type*} [DivisionRing E] (d₀ : ℤ) (T : ℕ) (C : ℕ → Matrix m m E) :
    Matrix m m (Laur E) :=
  fun i j => ∑ t ∈ Finset.range T, piPow (d₀ + t) * MNSeries.C (C t i j)

/-- The block lower triangular Toeplitz matrix of `C_0, …, C_{T-1}` modulo `π^N`. -/
def toepMat {R : Type*} [Zero R] (N T : ℕ) (C : ℕ → Matrix m m R) :
    Matrix (m × Fin N) (m × Fin N) R :=
  fun p q => if (q.2 : ℕ) ≤ p.2 ∧ (p.2 : ℕ) - q.2 < T then C ((p.2 : ℕ) - q.2) p.1 q.1 else 0

variable {E : Type*} [DivisionRing E]

/-- The coefficients of `∑ π^t C_t` at natural exponents. -/
theorem coeffL_lauOf (T : ℕ) (C : ℕ → Matrix m m E) (i j : m) (a : ℕ) :
    coeffL (lauOf 0 T C i j) a = if a < T then C a i j else 0 := by
  classical
  rw [lauOf, coeffL_sum]
  simp only [coeffL_piPow_mul, coeffL_C, zero_add, sub_eq_zero, Nat.cast_inj, Finset.sum_ite_eq,
    Finset.mem_range]

end Toep

end Counting
