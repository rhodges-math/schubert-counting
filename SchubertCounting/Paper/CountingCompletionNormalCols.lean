module

public import SchubertCounting.Paper.CountingCompletionStrictImage
public import SchubertCounting.Paper.CountingRankOrdTrunc
public import Mathlib.Algebra.Ring.GeomSum

/-!
# The column conditions

Let `L° D_0` be a basis of a lattice, with `L°` invertible, `W = (L°)⁻¹` lower unitriangular and
`D_0 = diag(π^{d_i})`. For a lower unitriangular `M` (for the canonical factors, `M = φ_a(L)`),
`M D_0` is a basis of the same lattice iff `D_0⁻¹ W M D_0` is integral (`latOf_eq_iff_isIntMat`),
since an integral unitriangular matrix has an integral inverse (`isIntUnit_of_unitri`). Entrywise
this gives the column conditions: for `i > j`, `ord(M_{ij} - f_{ij}) ≥ d_i - d_j` with
`f_{ij} = -∑_{j ≤ k < i} W_{ik} M_{kj}` (`rowTarget`, `mul_apply_rowTarget`, `isIntL_conj_iff`);
the condition at row `i` involves only the entries above row `i`.
-/

@[expose] public section

namespace Counting

open Matrix

section Nilpotent

variable {R : Type*} [Ring R] {s : ℕ}

/-- Powers of a strictly lower triangular matrix vanish near the diagonal. -/
theorem strict_pow_apply {T : Matrix (Fin s) (Fin s) R} (hT : ∀ i j, i ≤ j → T i j = 0)
    (k : ℕ) (i j : Fin s) (h : i.val < j.val + k) : (T ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero => exact one_apply_ne fun hij => by subst hij; omega
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : i.val < l.val + k
    · rw [ih i l hl, zero_mul]
    · rw [hT l j (Fin.le_iff_val_le_val.mpr (by omega)), mul_zero]

/-- A strictly lower triangular `s × s` matrix has `T^s = 0`. -/
theorem strict_pow_eq_zero {T : Matrix (Fin s) (Fin s) R} (hT : ∀ i j, i ≤ j → T i j = 0) :
    T ^ s = 0 :=
  Matrix.ext fun i j => strict_pow_apply hT s i j (by omega)

end Nilpotent

variable {D : Type*} [DivisionRing D] {s : ℕ}

/-- Lower unitriangular matrices over `D((π))`. -/
def IsUnitri (M : Matrix (Fin s) (Fin s) (Laur D)) : Prop :=
  (∀ i j, i < j → M i j = 0) ∧ ∀ i, M i i = 1

/-- Powers of integral matrices are integral. -/
theorem isIntMat_pow {M : Matrix (Fin s) (Fin s) (Laur D)} (hM : IsIntMat M) (k : ℕ) :
    IsIntMat (M ^ k) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [isIntL_one, isIntL_zero]
  | succ k ih => rw [pow_succ]; exact isIntMat_mul ih hM

/-- **An integral unitriangular matrix is a unit over `𝒪`**: its inverse is `∑_{k<s} (-T)^k`
with `T` the strictly lower part. -/
theorem isIntUnit_of_unitri {N : Matrix (Fin s) (Fin s) (Laur D)} (hN : IsIntMat N)
    (hu : IsUnitri N) : IsIntUnit N := by
  obtain ⟨T, hTdef⟩ : ∃ T, T = 1 - N := ⟨_, rfl⟩
  have hT : ∀ i j, i ≤ j → T i j = 0 := fun i j hij => by
    rcases hij.lt_or_eq with h | rfl
    · rw [hTdef, Matrix.sub_apply, one_apply_ne h.ne, hu.1 i j h, sub_zero]
    · rw [hTdef, Matrix.sub_apply, one_apply_eq, hu.2 i, sub_self]
  have hTi : IsIntMat T := fun i j => by
    rw [hTdef, Matrix.sub_apply, sub_eq_add_neg, Matrix.one_apply]
    split_ifs
    exacts [isIntL_add isIntL_one (isIntL_neg (hN i j)),
      isIntL_add isIntL_zero (isIntL_neg (hN i j))]
  have hN' : N = 1 - T := by rw [hTdef, sub_sub_cancel]
  refine ⟨hN, ∑ k ∈ Finset.range s, T ^ k, fun i j => ?_, ?_, ?_⟩
  · rw [Matrix.sum_apply]
    exact isIntL_sum _ fun k _ => isIntMat_pow hTi k i j
  · rw [hN', mul_neg_geom_sum, strict_pow_eq_zero hT, sub_zero]
  · rw [hN', geom_sum_mul_neg, strict_pow_eq_zero hT, sub_zero]

/-- The prescribed part `f_{ij} = -∑_{j ≤ k < i} W_{ik} M_{kj}` of the column conditions. -/
noncomputable def rowTarget (W M : Matrix (Fin s) (Fin s) (Laur D)) (i j : Fin s) : Laur D :=
  -∑ k ∈ Finset.univ.filter (fun k => j ≤ k ∧ k < i), W i k * M k j

/-- `(W M)_{ij} = M_{ij} - f_{ij}` for lower unitriangular `W` and lower triangular `M`. -/
theorem mul_apply_rowTarget {W M : Matrix (Fin s) (Fin s) (Laur D)} (hW : IsUnitri W)
    (hM : ∀ i j, i < j → M i j = 0) (i j : Fin s) :
    (W * M) i j = M i j - rowTarget W M i j := by
  rw [rowTarget, sub_neg_eq_add, Matrix.mul_apply, Finset.sum_filter]
  have key : ∀ k, W i k * M k j =
      (if k = i then M i j else 0) + if j ≤ k ∧ k < i then W i k * M k j else 0 := by
    intro k
    rcases lt_trichotomy k i with hk | rfl | hk
    · have h1 : k ≠ i := hk.ne
      by_cases hjk : j ≤ k
      · simp only [h1, hjk, hk, and_self, ↓reduceIte, zero_add]
      · have h2 : ¬(j ≤ k ∧ k < i) := fun h => hjk h.1
        simp only [h1, h2, ↓reduceIte, hM k j (not_le.mp hjk), mul_zero, add_zero]
    · simp only [lt_irrefl, and_false, ↓reduceIte, hW.2, one_mul, add_zero]
    · have h1 : k ≠ i := hk.ne'
      have h2 : ¬(j ≤ k ∧ k < i) := fun h => lt_asymm hk h.2
      simp only [h1, h2, ↓reduceIte, hW.1 i k hk, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Integrality of `π^{-a} x π^b` is the order condition `ord x ≥ a - b`. -/
theorem isIntL_conj_iff (x : Laur D) (a b : ℤ) :
    IsIntL (piPow (-a) * x * piPow b) ↔ ∀ t, t < a - b → coeffL x t = 0 := by
  rw [mul_assoc, ← piPow_comm, ← mul_assoc, piPow_mul]
  constructor
  · intro h t ht
    have := h (t + (-a + b)) (by omega)
    rwa [coeffL_piPow_mul, add_sub_cancel_right] at this
  · intro h t ht
    rw [coeffL_piPow_mul]
    exact h _ (by omega)

/-- `diag(π^{d_i})`. -/
noncomputable def dg (dd : Fin s → ℤ) : Matrix (Fin s) (Fin s) (Laur D) :=
  diagonal fun i => piPow (dd i)

private theorem dg_mul_dg (dd : Fin s → ℤ) : dg (D := D) (-dd) * dg dd = 1 := by
  rw [dg, dg, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; simp only [Pi.neg_apply, piPow_mul, neg_add_cancel, piPow_zero]

private theorem dg_mul_dg' (dd : Fin s → ℤ) : dg (D := D) dd * dg (-dd) = 1 := by
  rw [dg, dg, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; simp only [Pi.neg_apply, piPow_mul, add_neg_cancel, piPow_zero]

private theorem conj_apply (dd : Fin s → ℤ) (X : Matrix (Fin s) (Fin s) (Laur D)) (i j : Fin s) :
    (dg (-dd) * X * dg dd : Matrix (Fin s) (Fin s) (Laur D)) i j =
      piPow (-dd i) * X i j * piPow (dd j) := by
  simp only [dg, mul_diagonal, diagonal_mul, Pi.neg_apply]

/-- **A lower unitriangular `M` gives a basis `M D_0` of the lattice of `L° D_0`** iff
`D_0⁻¹ W M D_0` is integral, `W = (L°)⁻¹`. -/
theorem latOf_eq_iff_isIntMat {Lc W M : Matrix (Fin s) (Fin s) (Laur D)} {dd : Fin s → ℤ}
    (hWL : W * Lc = 1) (hLW : Lc * W = 1) (hu : IsUnitri (W * M)) :
    latOf (M * diagonal fun i => piPow (dd i)) = latOf (Lc * diagonal fun i => piPow (dd i)) ↔
      IsIntMat (dg (-dd) * (W * M) * dg dd) := by
  have hMN : M * dg dd = Lc * dg dd * (dg (-dd) * (W * M) * dg dd) := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Lc (dg dd) (dg (-dd)), dg_mul_dg', Matrix.mul_one, hLW, Matrix.one_mul]
  change latOf (M * dg dd) = latOf (Lc * dg dd) ↔ _
  constructor
  · intro h i j
    have hc : (M * dg dd) *ᵥ Pi.single j 1 ∈ latOf (Lc * dg dd) := by
      rw [← h]
      refine ⟨Pi.single j 1, fun c => ?_, rfl⟩
      rw [Pi.single_apply]; split_ifs; exacts [isIntL_one, isIntL_zero]
    obtain ⟨v, hv, hcv⟩ := hc
    have hv' : v = (dg (-dd) * (W * M) * dg dd) *ᵥ Pi.single j 1 := by
      have := congrArg (fun y => (dg (-dd) * W) *ᵥ y) hcv
      have e1 : dg (-dd) * W * (Lc * dg dd) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, hWL, Matrix.one_mul, dg_mul_dg]
      have e2 : dg (-dd) * W * (M * dg dd) = dg (-dd) * (W * M) * dg dd := by
        simp only [Matrix.mul_assoc]
      simp only [mulVec_mulVec, e1, one_mulVec] at this
      rw [e2] at this
      exact this.symm
    have := hv i
    rwa [hv', mulVec_single_apply, mul_one] at this
  · intro hN
    have hNu : IsUnitri (dg (-dd) * (W * M) * dg dd) := by
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · rw [conj_apply, hu.1 i j hij, mul_zero, zero_mul]
      · rw [conj_apply, hu.2 i, mul_one, piPow_mul, neg_add_cancel, piPow_zero]
    rw [hMN, latOf_mul_unit _ (isIntUnit_of_unitri hN hNu)]

end Counting
