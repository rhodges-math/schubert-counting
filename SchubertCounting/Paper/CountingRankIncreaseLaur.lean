module

public import SchubertCounting.Paper.CountingRankIncreaseCycle
public import SchubertCounting.Paper.CountingRankSecondMove

/-!
# The cycle vector (increasing the normalized rank)

In the transformed coordinates the upper left square is invertible over the series in `z`. The
coefficient of `z^l` in the Schur complement, from the starting vertex back to itself, is the
improving product `Q_{j_l} B_{j_{l-1}} ⋯ B_{j_2} P_{j_1}` up to sign. Hence the rank over
`𝔻_K(z)` is greater than `thl`.

Instead of the Schur complement we exhibit `thl + 1` vectors in the image of
`M' = M(Y ⊗ I_l) + z M(edges)` over `E((z))` whose constant terms are independent: the images
`M'(e_j ⊗ e_p)` for `th` independent columns `j` of `M(Y)`, and `z^{-l} M' ξ` for the cycle vector
`ξ = ∑_p (-z)^p x_p ⊗ e_p`, which equals `± (C_i ⊗ E_{ab}) x_{l-1} ⊗ e_0`.

* `ker_of_constTerm`: a matrix over `E[[z]]` whose constant term has trivial kernel has trivial
  kernel over `E((z))`;
* `affZ_cycVec`: `M' ξ z^{-l} = ± (C_i ⊗ E_{ab}) x_{l-1} ⊗ e_0`.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

section Low

variable {E : Type*} [DivisionRing E] {m N : Type*} [Fintype m] [Fintype N]

omit [Fintype m] in
/-- A matrix with trivial kernel has rank equal to its number of columns. -/
theorem card_le_rightRank_of_ker {R : Type*} [DivisionRing R] (A : Matrix m N R)
    (hA : ∀ v, A *ᵥ v = 0 → v = 0) : Fintype.card N ≤ rightRank A := by
  have := rightRank_add_rightNullity A
  have h0 : rightNullity A = 0 := Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun v hv =>
    (Submodule.mem_bot _).mpr (hA v (mem_rightKer.mp hv)))
  omega

omit [Fintype m] in
/-- **Independence from the constant terms.** -/
theorem ker_of_constTerm (W : Matrix m N (Laur E)) (hW : ∀ i j, ∀ d < 0, coeffL (W i j) d = 0)
    (h0 : ∀ v, W.map (fun x => coeffL x 0) *ᵥ v = 0 → v = 0) :
    ∀ v, W *ᵥ v = 0 → v = 0 := by
  intro v hv
  by_contra hne
  obtain ⟨μ, hlow, hμ⟩ := exists_low_laurCoeffVec hne
  apply hμ
  apply h0
  funext i
  have := congrArg (fun w => coeffL (w i) μ) hv
  simp only [Matrix.mulVec, dotProduct, coeffL_sum, Pi.zero_apply, coeffL_zero] at this
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (coeffL_mul_low (x := W i j) (y := v j) (p := 0) (q := μ) (hW i j)
    (fun d hd => by simpa [laurCoeffVec] using congrFun (hlow d hd) j)).2
  rw [zero_add] at h
  rw [h]
  rfl

/-- Constant vectors over `E((z))`. -/
def laurVec {σ : Type*} (v : σ → E) : σ → Laur E := fun s => MNSeries.C (v s)

omit [Fintype m] in
/-- `(P₀ + z P₁) v = P₀ v + z P₁ v` for a constant vector `v`. -/
theorem affZ_mulVec_laurVec (P₀ P₁ : Matrix m N E) (v : N → E) :
    affZ P₀ P₁ *ᵥ laurVec v =
      fun s => MNSeries.C ((P₀ *ᵥ v) s) + piPow 1 * MNSeries.C ((P₁ *ᵥ v) s) := by
  funext s
  simp only [affZ, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, RingHom.map_mulVec]
  rfl

omit [Fintype m] in
/-- `A (v c) = (A v) c`. -/
theorem mulVec_rmul {R : Type*} [Ring R] (A : Matrix m N R) (v : N → R) (c : R) :
    A *ᵥ (fun s => v s * c) = fun t => (A *ᵥ v) t * c := by
  funext t
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

end Low

variable {E : Type*} [DivisionRing E] {K : Type*} [Field K] [Algebra K E]
  {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {len : ℕ}

variable (E) in
/-- The coefficient `(-1)^p z^{p - l}` at step `p` of the cycle (`l = len + 1`). -/
noncomputable def cycCoeff (len : ℕ) (p : Fin (len + 1)) : Laur E :=
  MNSeries.C ((-1 : E) ^ (p : ℕ)) * piPow ((p : ℤ) - (len + 1))

/-- `z c_{p} + c_{p+1} = 0`. -/
theorem piPow_mul_cycCoeff_succ (p : Fin len) :
    piPow 1 * cycCoeff E len p.castSucc + cycCoeff E len p.succ = 0 := by
  simp only [cycCoeff, Fin.val_castSucc, Fin.val_succ]
  rw [← mul_assoc, piPow_comm, mul_assoc, piPow_mul,
    show (1 : ℤ) + ((p : ℕ) - (len + 1)) = (((p : ℕ) + 1 : ℕ) : ℤ) - (len + 1) by push_cast; ring,
    ← add_mul, ← map_add, pow_succ, mul_neg_one, add_neg_cancel, map_zero, zero_mul]

/-- `z c_{l-1} = (-1)^{l-1}`. -/
theorem piPow_mul_cycCoeff_last :
    piPow 1 * cycCoeff E len (Fin.last len) = MNSeries.C ((-1 : E) ^ len) := by
  simp only [cycCoeff, Fin.val_last]
  rw [← mul_assoc, piPow_comm, mul_assoc, piPow_mul,
    show (1 : ℤ) + ((len : ℤ) - (len + 1)) = 0 by ring, piPow_zero, mul_one]

/-- **The cycle vector** `ξ = ∑_p x_p ⊗ e_p c_p`. -/
noncomputable def cycVec (xs : Fin (len + 1) → Fin n × ι → E) :
    Fin n × (ι × Fin (len + 1)) → Laur E :=
  fun s => MNSeries.C (xs s.2.2 (s.1, s.2.1)) * cycCoeff E len s.2.2

omit [Fintype ι] [DecidableEq ι] in
/-- The cycle vector is the sum over the positions of the chain of its lifted points. -/
theorem cycVec_eq_sum (xs : Fin (len + 1) → Fin n × ι → E) :
    cycVec xs = ∑ p, fun s => laurVec (cycLift (xs p) p) s * cycCoeff E len p := by
  funext s
  rw [Finset.sum_apply, Finset.sum_eq_single s.2.2 (fun p _ hp => by
    simp [laurVec, cycLift, Ne.symm hp]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [cycVec, laurVec, cycLift]

/-- **`M' ξ = ± (C_i ⊗ E_{ab}) x_{l-1} ⊗ e_0`** for a chain `x_0, …, x_{l-1}` with directions
`ds`, closed by the last direction. -/
theorem affZ_cycVec (C : F → Matrix (Fin n) (Fin n) E) (Y : F → Matrix ι ι K)
    (xs : Fin (len + 1) → Fin n × ι → E) (ds : Fin (len + 1) → F × ι × ι)
    (h0 : tensMat C Y *ᵥ xs 0 = 0)
    (hs : ∀ p : Fin len, tensMat C Y *ᵥ xs p.succ = dirMat C (ds p.castSucc) *ᵥ xs p.castSucc)
    (s : Fin n × (ι × Fin (len + 1))) :
    (affZ (tensMat C (cycBase Y)) (tensMat C (cycEdges (K := K) ds)) *ᵥ cycVec xs) s =
      if s.2.2 = 0 then
        MNSeries.C ((-1) ^ len * (dirMat C (ds (Fin.last len)) *ᵥ xs (Fin.last len)) (s.1, s.2.1))
      else 0 := by
  obtain ⟨a, b, q⟩ := s
  rw [cycVec_eq_sum, Matrix.mulVec_sum, Finset.sum_apply]
  simp only [mulVec_rmul, affZ_mulVec_laurVec, tensMat_cycBase_mulVec,
    tensMat_cycEdges_mulVec, cycLift, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single q (fun p _ hp => by simp [Ne.symm hp])
    (fun h => absurd (Finset.mem_univ _) h)]
  have hpred : ∀ p : Fin (len + 1), (q = p + 1 ↔ p = q - 1) := fun p => by
    constructor <;> intro h <;> subst h <;> simp
  simp only [hpred]
  rw [Finset.sum_eq_single (q - 1) (fun p _ hp => by simp [hp])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true]
  induction q using Fin.cases with
  | zero =>
    have hl : (0 : Fin (len + 1)) - 1 = Fin.last len :=
      sub_eq_iff_eq_add.mpr (Fin.last_add_one len).symm
    simp only [ite_true, h0, Pi.zero_apply, map_zero, zero_mul, zero_add, hl]
    rw [piPow_comm, mul_assoc, piPow_mul_cycCoeff_last, ← map_mul]
    congr 1
    exact ((Commute.neg_one_left _).pow_left len).eq.symm
  | succ r =>
    have hl : r.succ - 1 = r.castSucc := sub_eq_iff_eq_add.mpr (Fin.coeSucc_eq_succ).symm
    simp only [Fin.succ_ne_zero, ite_false, hl, hs r]
    rw [piPow_comm, mul_assoc, ← mul_add, add_comm, piPow_mul_cycCoeff_succ, mul_zero]

end Counting
