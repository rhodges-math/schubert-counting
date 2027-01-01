module

public import SchubertCounting.Paper.CountingRankSecondWong
public import SchubertCounting.Paper.CountingRankSetup

/-!
# Directions and slices

For a division ring `E` with a central field `K`, `n × n` matrices `C_i` over `E` and a second
factor indexed by a finite type `ι`:

* `tensMat C Y = ∑_i C_i ⊗ Y_i` (`Y_i ∈ Mat_ι(K)`), the matrix `M(Y)` over `E`;
* `dirMat C (i, a, b) = C_i ⊗ E_{ab}`, the directions `C_i ⊗ E_{ab}`, where the `E_{ab}` are all
  the matrix units; `tensMat C Y` is their combination with the central coefficients
  `(Y_i)_{ab}` (`map_le_dirSum`);
* `sliceSum L = L^{⊕ι}` (the space of vectors whose slices in the second factor all belong to
  `L`), of dimension `|ι| dim L` (`finrank_sliceSum`); `sliceSpan X` is the right span of all
  the second-factor slices of the vectors of `X`;
* `dirSum_sliceSum_le`: the directions take `L^{⊕ι}` into `C(L)^{⊕ι}`;
  `sliceSum_imgSum_le`: since every matrix unit occurs, `C(L)^{⊕h} ⊆ Z`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

variable {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
  {F : Type*} [Fintype F] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`M(Y) = ∑_i C_i ⊗ Y_i`** over `E`, rows and columns `(p, a)`. -/
def tensMat (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix ι ι K) :
    Matrix (Fin n × ι) (Fin n × ι) E :=
  fun p q => ∑ i, C i p.1 q.1 * algebraMap K E (Y i p.2 q.2)

omit [Fintype F] [Fintype ι] in
/-- **The directions `C_i ⊗ E_{ab}`.** -/
def dirMat (C : F → Matrix (Fin n) (Fin n) E) (d : F × ι × ι) :
    Matrix (Fin n × ι) (Fin n × ι) E :=
  fun p q => if p.2 = d.2.1 ∧ q.2 = d.2.2 then C d.1 p.1 q.1 else 0

/-- The rkSlice of `x` at `a` in the second factor. -/
def rkSlice (x : Fin n × ι → E) (a : ι) : Fin n → E := fun p => x (p, a)

omit [Fintype ι] in
/-- `v` placed in the rkSlice `a`. -/
def rkPlace (a : ι) (v : Fin n → E) : Fin n × ι → E := fun q => if q.2 = a then v q.1 else 0

omit [Fintype F] [Fintype ι] in
/-- A direction applied to a vector. -/
theorem dirMat_mulVec_eq (C : F → Matrix (Fin n) (Fin n) E) (d : F × ι × ι)
    (x : Fin n × ι → E) [Fintype ι] :
    dirMat C d *ᵥ x = rkPlace d.2.1 (C d.1 *ᵥ rkSlice x d.2.2) := by
  funext q
  simp only [Matrix.mulVec, dotProduct, dirMat, rkPlace, rkSlice, Fintype.sum_prod_type]
  by_cases hq : q.2 = d.2.1
  · simp only [hq, true_and, ite_true, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  · simp [hq]

omit [Fintype F] in
/-- A vector is the sum of its placed slices. -/
theorem sum_rkPlace_rkSlice (x : Fin n × ι → E) : ∑ a, rkPlace a (rkSlice x a) = x := by
  funext q
  simp [Finset.sum_apply, rkPlace, rkSlice]

omit [Fintype F] [Fintype ι] in
/-- `rkPlace a` is right linear. -/
theorem rkPlace_add (a : ι) (v w : Fin n → E) : rkPlace a (v + w) = rkPlace a v + rkPlace a w := by
  funext q; simp only [rkPlace, Pi.add_apply]; split_ifs <;> simp

omit [Fintype F] [Fintype ι] in
/-- Placing a column in slice `a` commutes with right scalars. -/
theorem rkPlace_smul (a : ι) (c : Eᵐᵒᵖ) (v : Fin n → E) : rkPlace a (c • v) = c • rkPlace a v := by
  funext q; simp only [rkPlace, Pi.smul_apply]; split_ifs <;> simp

omit [Fintype F] [Fintype ι] in
/-- Placing the zero column gives zero. -/
theorem rkPlace_zero (a : ι) : rkPlace a (0 : Fin n → E) = 0 := by
  funext q; simp [rkPlace]

omit [Fintype F] [Fintype ι] [DecidableEq ι] in
/-- Reversing a triple sum. -/
theorem rk_sum_comm3 {A B C M : Type*} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M]
    (f : A → B → C → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  rw [Finset.sum_comm]

/-- `M(Y)` is the combination `∑_{i,b,a} (Y_i)_{ab} (C_i ⊗ E_{ab})` of the directions with
central coefficients. -/
theorem tensMat_mulVec (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix ι ι K)
    (x : Fin n × ι → E) :
    tensMat C Y *ᵥ x = ∑ i, ∑ b, ∑ a,
      MulOpposite.op (algebraMap K E (Y i a b)) • (dirMat C (i, a, b) *ᵥ x) := by
  funext q
  simp only [Finset.sum_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, dirMat_mulVec_eq, rkPlace, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [Matrix.mulVec, dotProduct, rkSlice, tensMat, Fintype.sum_prod_type, Finset.sum_mul]
  conv_rhs => rw [rk_sum_comm3]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_assoc, Algebra.commutes]

/-- `M(Y) S ⊆ ∑_d (C_i ⊗ E_{ab}) S`. -/
theorem map_le_dirSum (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix ι ι K)
    (S : Submodule Eᵐᵒᵖ (Fin n × ι → E)) :
    S.map (mulVecRight (tensMat C Y)) ≤ dirSum (dirMat C) S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mulVecRight_apply, tensMat_mulVec]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun b _ => Submodule.sum_mem _
    fun a _ => Submodule.smul_mem _ _ (mulVec_mem_dirSum (dirMat C) _ hx)

end Counting
