module

public import SchubertCounting.Paper.CountingRankEvalNoShrink
public import SchubertCounting.Paper.CountingRankEvalSys

/-!
# Block computations for the common invertible evaluation

* `dehomogenize`: if the homogenized family `C_j = diag(B_j, [j = 0])` has an invertible
  substitution `∑_j C_j ⊗ Y_j` over a field `K`, then `Y₀` is invertible and the affine pencil
  `B₀ + ∑ᵢ Bᵢ Uᵢ` is invertible at `Uᵢ = Yᵢ Y₀⁻¹` (right multiplication by `I ⊗ Y₀⁻¹`);
* `evalPencil_blockDiagonal'`, `flatMat_evalPencilR_blockDiagonal'`: a direct sum of pencils
  evaluates to the direct sum of the evaluations;
* `isUnit_block_of_isUnit`: each diagonal block of an invertible block-diagonal matrix over a
  field is invertible.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix
open scoped Kronecker

variable {K : Type*} [Field K]

/-- Over a field, a square matrix killing no nonzero vector is invertible. -/
theorem isUnit_of_ker {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (h : ∀ v, M *ᵥ v = 0 → v = 0) : IsUnit M :=
  Matrix.mulVec_injective_iff_isUnit.mp fun u v huv =>
    sub_eq_zero.mp (h _ (by rw [mulVec_sub, huv, sub_self]))

variable {k : Type*} [Field k] [Algebra k K] {ι n : Type*} [Fintype ι] [Fintype n]
  [DecidableEq n] {h : ℕ}

/-- `∑_j B_j ⊗ Y_j` over `K`, for matrices `B_j` over `k` and `Y_j ∈ Mat_h(K)`. -/
def kronSum {F m : Type*} [Fintype F] (B : F → Matrix m m k) (Y : F → Matrix (Fin h) (Fin h) K) :
    Matrix (m × Fin h) (m × Fin h) K :=
  ∑ j, (B j).map (algebraMap k K) ⊗ₖ Y j

omit [Fintype ι] [Fintype n] [DecidableEq n] in
/-- The entries of `∑_j B_j ⊗ Y_j`. -/
theorem kronSum_apply {F m : Type*} [Fintype F] (B : F → Matrix m m k)
    (Y : F → Matrix (Fin h) (Fin h) K) (p q : m × Fin h) :
    kronSum B Y p q = ∑ j, algebraMap k K (B j p.1 q.1) * Y j p.2 q.2 := by
  simp [kronSum, Matrix.sum_apply, kroneckerMap_apply]

/-- **Dehomogenization.** If `∑_j diag(B_j, [j = 0]) ⊗ Y_j` is invertible, then `Y₀` is
invertible and the affine pencil `B₀ + ∑ᵢ Bᵢ Uᵢ` is invertible at `Uᵢ = Yᵢ Y₀⁻¹`. -/
theorem dehomogenize (B : Option ι → Matrix n n k) (Y : Option ι → Matrix (Fin h) (Fin h) K)
    (hA : IsUnit (kronSum (extraSummand B) Y)) :
    IsUnit (flatMat (evalPencilR B fun i => Y (some i) * (Y none)⁻¹)) := by
  have hker := fun w (hw : kronSum (extraSummand B) Y *ᵥ w = 0) => eq_zero_of_isUnit_mulVec hA hw
  -- the first block `∑_j B_j ⊗ Y_j` is invertible
  have hP : IsUnit (kronSum B Y) := isUnit_of_ker _ fun v hv => by
    have hw := hker (fun p => p.1.elim (fun s => v (s, p.2)) fun _ => 0) (by
      ext ⟨s | u, a⟩
      · have := congrFun hv (s, a)
        simpa [Matrix.mulVec, dotProduct, kronSum_apply, Fintype.sum_prod_type,
          Fintype.sum_sum_type, extraSummand] using this
      · simp [Matrix.mulVec, dotProduct, kronSum_apply, Fintype.sum_prod_type,
          Fintype.sum_sum_type, extraSummand])
    funext ⟨s, a⟩
    exact congrFun hw (Sum.inl s, a)
  -- the last block `Y₀` is invertible
  have hY : IsUnit (Y none) := isUnit_of_ker _ fun u hu => by
    have hw := hker (fun p => p.1.elim (fun _ => 0) fun _ => u p.2) (by
      ext ⟨s | v, a⟩
      · simp [Matrix.mulVec, dotProduct, kronSum_apply, Fintype.sum_prod_type,
          Fintype.sum_sum_type, extraSummand]
      · have := congrFun hu a
        simpa [Matrix.mulVec, dotProduct, kronSum_apply, Fintype.sum_prod_type,
          Fintype.sum_sum_type, extraSummand, Fintype.sum_option] using this)
    funext a
    exact congrFun hw (Sum.inr (), a)
  have hdet : IsUnit (Y none).det := (Matrix.isUnit_iff_isUnit_det _).mp hY
  have hD : IsUnit ((1 : Matrix n n K) ⊗ₖ (Y none)⁻¹) :=
    ⟨⟨(1 : Matrix n n K) ⊗ₖ (Y none)⁻¹, (1 : Matrix n n K) ⊗ₖ Y none, by
      rw [← mul_kronecker_mul, one_mul, nonsing_inv_mul _ hdet, one_kronecker_one], by
      rw [← mul_kronecker_mul, one_mul, mul_nonsing_inv _ hdet, one_kronecker_one]⟩, rfl⟩
  have heq : flatMat (evalPencilR B fun i => Y (some i) * (Y none)⁻¹) =
      kronSum B Y * ((1 : Matrix n n K) ⊗ₖ (Y none)⁻¹) := by
    rw [flatMat_evalPencilR, kronSum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_kronecker_mul, Matrix.mul_one]
    congr 1
    cases j with
    | none => exact (mul_nonsing_inv _ hdet).symm
    | some i => rfl
  rw [heq]
  exact hP.mul hD

/-- Each diagonal block of an invertible block-diagonal matrix over a field is invertible. -/
theorem isUnit_block_of_isUnit {κ : Type*} [Fintype κ] [DecidableEq κ] {m : κ → Type*}
    [∀ t, Fintype (m t)] [∀ t, DecidableEq (m t)] (M : ∀ t, Matrix (m t) (m t) K)
    (hM : IsUnit (blockDiagonal' M)) (t : κ) : IsUnit (M t) := by
  refine isUnit_of_ker _ fun v hv => ?_
  set w : (Σ t, m t) → K := fun x => if ht : x.1 = t then v (ht ▸ x.2) else 0
  have hw := eq_zero_of_isUnit_mulVec hM (w := w) (by
    ext ⟨t', y⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Pi.zero_apply]
    rw [Finset.sum_eq_single t' (fun t'' _ ht'' => Finset.sum_eq_zero fun x _ => by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm ht''), zero_mul]) (by simp)]
    by_cases ht : t' = t
    · subst ht
      simpa [w, blockDiagonal'_apply_eq, Matrix.mulVec, dotProduct] using congrFun hv y
    · simp [w, ht])
  funext x
  have := congrFun hw ⟨t, x⟩
  simpa [w] using this

section Blocks

variable {κ : Type*} [DecidableEq κ] {m : κ → ℕ}

/-- A direct sum of pencils evaluates over a division ring to the direct sum. -/
theorem evalPencil_blockDiagonal' {E : Type*} [DivisionRing E] [Algebra k E]
    (B : (t : κ) → Option ι → Matrix (Fin (m t)) (Fin (m t)) k) (X : ι → E) :
    evalPencil (fun j => blockDiagonal' fun t => B t j) X =
      blockDiagonal' fun t => evalPencil (B t) X := by
  ext ⟨t, a⟩ ⟨t', b⟩
  by_cases ht : t = t'
  · subst ht; simp [evalPencil, blockDiagonal'_apply_eq]
  · simp [evalPencil, blockDiagonal'_apply_ne _ _ _ ht]

omit [Fintype n] [DecidableEq n] in
/-- A direct sum of pencils evaluates at matrices to the direct sum, after regrouping the
indices `(Σ t, [m t]) × [h] ≃ Σ t, [m t] × [h]`. -/
theorem flatMat_evalPencilR_blockDiagonal'
    (B : (t : κ) → Option ι → Matrix (Fin (m t)) (Fin (m t)) k)
    (Z : ι → Matrix (Fin h) (Fin h) K) :
    reindex (Equiv.sigmaProdDistrib _ _) (Equiv.sigmaProdDistrib _ _)
        (flatMat (evalPencilR (fun j => blockDiagonal' fun t => B t j) Z)) =
      blockDiagonal' fun t => flatMat (evalPencilR (B t) Z) := by
  ext ⟨t, a, c⟩ ⟨t', b, d⟩
  by_cases ht : t = t'
  · subst ht
    simp [flatMat, evalPencilR, blockDiagonal'_apply_eq, Equiv.sigmaProdDistrib]
  · simp [flatMat, evalPencilR, blockDiagonal'_apply_ne _ _ _ ht, Equiv.sigmaProdDistrib]

end Blocks

end Counting
