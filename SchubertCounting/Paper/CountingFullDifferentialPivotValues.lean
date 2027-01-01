module

public import SchubertCounting.Paper.CountingFullDifferentialLogSquare
public import SchubertCounting.Paper.CountingTriangleLatticeTranspose

/-! # The logarithmic differentials of the intrinsic pivot entries -/

@[expose] public section

namespace Counting

open Matrix FullDifferential

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K] [AddCommGroup V]
    [Module K V] [Module k V]
local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

namespace LowerBruhatForm

/-- Logarithmic differentials of the diagonal tail entries, read in pivot row order. -/
def logPivots (D : Derivation k K V) {A : U} (F : LowerBruhatForm A) : Fin (m + 1) → V :=
  fun i => logDerivative D (F.upper.val (F.perm.symm i) (F.perm.symm i))

/-- The logarithmic pivot at a permuted row is the logarithmic derivative of the diagonal entry. -/
theorem logPivots_at_perm (D : Derivation k K V) {A : U} (F : LowerBruhatForm A)
    (i : Fin (m + 1)) :
    F.logPivots D (F.perm i) = logDerivative D (F.upper.val i i) := by
  simp [logPivots]

/-- The logarithmic pivots are independent of the chosen Bruhat form. -/
theorem logPivots_eq (D : Derivation k K V) {A : U} (F G : LowerBruhatForm A) :
    F.logPivots D = G.logPivots D := by
  funext i
  unfold logPivots
  rw [← F.perm_eq G, F.diagonal_eq G]

end LowerBruhatForm

/-- The intrinsic logarithmic pivot vector of an invertible matrix. -/
noncomputable def matrixLogPivots (D : Derivation k K V) (A : U) : Fin (m + 1) → V :=
  (Classical.choice (exists_lowerBruhatForm A)).logPivots D

/-- The logarithmic pivots of the matrix are those of any lower Bruhat form. -/
theorem matrixLogPivots_eq (D : Derivation k K V) {A : U} (F : LowerBruhatForm A) :
    matrixLogPivots D A = F.logPivots D :=
  LowerBruhatForm.logPivots_eq D _ _

namespace LowerBruhatForm

/-- Transposition reads the original tail in column order. -/
theorem matrixLogPivots_transpose {A : U} (D : Derivation k K V) (F : LowerBruhatForm A)
    (i : Fin (m + 1)) :
    matrixLogPivots D (pivotTranspose A) i = logDerivative D (F.upper.val i i) := by
  obtain ⟨G, hg, hval⟩ := F.exists_transposeForm
  rw [matrixLogPivots_eq D G, logPivots, hval, hg]
  change logDerivative D (F.upper.val (F.perm.symm (F.perm i)) (F.perm.symm (F.perm i)) *
    F.lower.val (F.perm i) (F.perm i)) = _
  rw [Equiv.symm_apply_apply, F.lowerUni.2, mul_one]

/-- Selecting an adjacent column exchange preserves the logarithmic pivots. -/
theorem log_column_select {A : U} (D : Derivation k K V) (F : LowerBruhatForm A) (i : Fin m)
    (_h : F.perm (letterRight (n := m + 1) i) < F.perm (letterLeft (n := m + 1) i) ∨
      upperColumnRatio F.upper i = 0) :
    ∃ G : LowerBruhatForm (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)),
      G.perm = F.perm * adjSwap (n := m + 1) i ∧
      G.lower.val = F.lower.val * shear (F.perm (letterLeft (n := m + 1) i))
        (F.perm (letterRight (n := m + 1) i)) (upperColumnRatio F.upper i) ∧
      G.logPivots D = F.logPivots D := by
  obtain ⟨G, hPerm, hLower, _, hdiag⟩ := F.column_select_data i _h
  refine ⟨G, hPerm, hLower, funext fun j => ?_⟩
  unfold logPivots
  rw [hdiag, hPerm]
  let s := adjSwap (n := m + 1) i
  have hs (j) : s (s j) = j :=
    Equiv.swap_apply_self (letterLeft (n := m + 1) i) (letterRight (n := m + 1) i) j
  change logDerivative D (F.upper.val (s (s (F.perm.symm j))) (s (s (F.perm.symm j)))) = _
  rw [hs]

/-- An omitted adjacent column exchange changes just the reflected pair of
logarithmic pivots by the two integral increment formulas. -/
theorem log_column_omit {A : U} (D : Derivation k K V) (F : LowerBruhatForm A) (i : Fin m)
    (_h : F.perm (letterLeft (n := m + 1) i) < F.perm (letterRight (n := m + 1) i))
    (_ht : upperColumnRatio F.upper i ≠ 0) :
    let q := (upperColumnRatio F.upper i)⁻¹
    ∃ G : LowerBruhatForm (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i)),
      G.perm = F.perm ∧
      G.lower.val = F.lower.val * shear (F.perm (letterRight (n := m + 1) i))
        (F.perm (letterLeft (n := m + 1) i)) q ∧
      ∃ (η : V) (e : PivotExchange (F.logPivots D) (G.logPivots D) (logDerivative D q) η),
        e.left = F.perm (letterLeft (n := m + 1) i) ∧
        e.right = F.perm (letterRight (n := m + 1) i) := by
  intro q
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  let s := adjSwap (n := m + 1) i
  obtain ⟨G, hPerm, hLower, _, hdiag⟩ := F.column_omit_data i _h _ht
  let a := F.logPivots D
  let b := G.logPivots D
  let ξ := logDerivative D q
  let η := a (F.perm l) - a (F.perm r) + ξ
  have hq : q ≠ 0 := inv_ne_zero _ht
  have hL : s l = r := Equiv.swap_apply_left l r
  have hR : s r = l := Equiv.swap_apply_right l r
  have hl : b (F.perm l) = a (F.perm r) - ξ := by
    simp only [b, a, logPivots, hPerm, Equiv.symm_apply_apply]
    rw [hdiag, ite_eq_left rfl, hL, logDerivative_mul D (inv_ne_zero hq) (F.upperBorel.2 r).ne_zero,
      logDerivative_inv D hq, neg_add_eq_sub]
  have hr : b (F.perm r) = a (F.perm l) + ξ := by
    simp only [b, a, logPivots, hPerm, Equiv.symm_apply_apply]
    rw [hdiag, ite_eq_right (letterLeft_ne_letterRight (n := m + 1) i).symm, ite_eq_left rfl, hR,
      logDerivative_mul D (neg_ne_zero.mpr hq) (F.upperBorel.2 l).ne_zero,
          logDerivative_neg, add_comm]
  refine ⟨G, hPerm, hLower, η, ⟨F.perm l, F.perm r,
    F.perm.injective.ne (letterLeft_ne_letterRight (n := m + 1) i), hl, hr, ?_, ?_, ?_⟩, rfl, rfl⟩
  · change b (F.perm l) = a (F.perm l) - η
    rw [hl]
    dsimp only [η]
    abel
  · change b (F.perm r) = a (F.perm r) + η
    rw [hr]
    dsimp only [η]
    abel
  · intro j hjl hjr
    have hneL : F.perm.symm j ≠ letterLeft (n := m + 1) i :=
      fun h => hjl (by
        change j = F.perm (letterLeft (n := m + 1) i)
        rw [← h, Equiv.apply_symm_apply])
    have hneR : F.perm.symm j ≠ letterRight (n := m + 1) i :=
      fun h => hjr (by
        change j = F.perm (letterRight (n := m + 1) i)
        rw [← h, Equiv.apply_symm_apply])
    simp only [logPivots, hPerm, hdiag, ite_eq_right hneL, ite_eq_right hneR,
      adjSwap_apply_of_ne (n := m + 1) i hneL hneR, one_mul]

end LowerBruhatForm
end Counting
