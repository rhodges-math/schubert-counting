module

public import SchubertCounting.Paper.CountingValuedChartRoot
public import SchubertCounting.Paper.CountingSpanDiagLiftBasic

/-! # Diagonal rescaling of the two simple root subgroups -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- The diagonal scaling of the lower row in a simple pair. -/
def simpleRescaleEntries (i : Fin (n - 1)) (q : K) (k : Fin n) : K :=
  if k = letterRight i then q else 1

/-- The diagonal unit conjugating the unit lower shear to the shear with its given coefficient. -/
def simpleRescaleUnit (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    (Matrix (Fin n) (Fin n) K)ˣ :=
  upperDiagonalUnit (simpleRescaleEntries i q) fun _ => by
    unfold simpleRescaleEntries
    split_ifs
    · exact hq
    · exact one_ne_zero

/-- The rescaling matrix is diagonal. -/
theorem simpleRescaleUnit_isDiag (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    IsDiagUnit (simpleRescaleUnit i hq).val := by
  refine ⟨fun _ _ h => diagonal_apply_ne _ h, fun k => ?_⟩
  change IsUnit (diagonal (simpleRescaleEntries i q) k k)
  rw [diagonal_apply_eq]
  apply isUnit_iff_ne_zero.mpr
  unfold simpleRescaleEntries
  split_ifs
  · exact hq
  · exact one_ne_zero

/-- Diagonal conjugation scales a shear on the left by its row entry and on the right by
the inverse column entry. -/
theorem upperDiagonalUnit_shear_conj (d : Fin n → K) (hd : ∀ i, d i ≠ 0)
    {a b : Fin n} (hab : a ≠ b) (q : K) :
    upperDiagonalUnit d hd * shearMatrixUnit hab q * (upperDiagonalUnit d hd)⁻¹ =
      shearMatrixUnit hab (d a * q * (d b)⁻¹) := by
  apply Units.ext
  change diagonal d * (1 + single a b q) * diagonal (fun i => (d i)⁻¹) =
    1 + single a b (d a * q * (d b)⁻¹)
  have hdiag : diagonal d * diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hd _), diagonal_one]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hdiag]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- A fixed diagonal rescaling gives the upper simple shear with inverse coefficient. -/
theorem simpleRescaleUnit_upper_conj (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    simpleRescaleUnit i hq * simpleUpperUnit i (1 : K) * (simpleRescaleUnit i hq)⁻¹ =
      simpleUpperUnit i q⁻¹ := by
  rw [simpleRescaleUnit, simpleUpperUnit, upperDiagonalUnit_shear_conj]
  simp [simpleUpperUnit, simpleRescaleEntries, letterLeft_ne_letterRight i]

/-- A fixed diagonal rescaling gives the lower simple shear with the desired coefficient. -/
theorem simpleRescaleUnit_lower_conj (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    simpleRescaleUnit i hq * simpleLowerUnit i (1 : K) * (simpleRescaleUnit i hq)⁻¹ =
      simpleLowerUnit i q := by
  rw [simpleRescaleUnit, simpleLowerUnit, upperDiagonalUnit_shear_conj]
  simp [simpleLowerUnit, simpleRescaleEntries, letterLeft_ne_letterRight i]

/-- The inverse rescaling conjugated by the swap occupies the other diagonal position. -/
theorem simpleRescaleUnit_swap_inv_val (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    (permMatrixUnit K n (adjSwap i) * (simpleRescaleUnit i hq)⁻¹ *
      permMatrixUnit K n (adjSwap i)).val =
      diagonal (fun k => (simpleRescaleEntries i q (adjSwap i k))⁻¹) := by
  let C := permMatrixUnit K n (adjSwap i) * (simpleRescaleUnit i hq)⁻¹ *
    permMatrixUnit K n (adjSwap i)
  have hC : IsDiagUnit C.val :=
    isDiagUnit_adjSwap_conj (isDiagUnit_inv (simpleRescaleUnit_isDiag i hq)) i
  rw [show (permMatrixUnit K n (adjSwap i) * (simpleRescaleUnit i hq)⁻¹ *
    permMatrixUnit K n (adjSwap i)).val = C.val from rfl, diagUnit_eq_diagonal hC]
  congr 1
  funext k
  change (permBlock (adjSwap i) * (simpleRescaleUnit i hq).inv * permBlock (adjSwap i) :
    Matrix (Fin n) (Fin n) K) k k = _
  rw [diag_adjSwap_conj]
  exact diagonal_apply_eq _ _

/-- Moving the inverse rescaling across the swap changes the rank-one diagonal as required. -/
theorem simpleRescaleUnit_diag_factor (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    simpleRescaleUnit i hq * simpleDiagonalUnit i (one_ne_zero : (1 : K) ≠ 0) *
      (permMatrixUnit K n (adjSwap i) * (simpleRescaleUnit i hq)⁻¹ *
        permMatrixUnit K n (adjSwap i)) = simpleDiagonalUnit i hq := by
  apply Units.ext
  change diagonal (simpleRescaleEntries i q) * diagonal (simpleDiagonalEntries i (1 : K)) *
      (permMatrixUnit K n (adjSwap i) * (simpleRescaleUnit i hq)⁻¹ *
        permMatrixUnit K n (adjSwap i)).val = diagonal (simpleDiagonalEntries i q)
  rw [simpleRescaleUnit_swap_inv_val, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  have hlr : letterLeft i ≠ letterRight i := letterLeft_ne_letterRight i
  by_cases hL : k = letterLeft i
  · subst k
    have hR : adjSwap i (letterLeft i) = letterRight i := Equiv.swap_apply_left _ _
    simp [simpleRescaleEntries, simpleDiagonalEntries, hR, hlr]
  by_cases hR : k = letterRight i
  · subst k
    have hL' : adjSwap i (letterRight i) = letterLeft i := Equiv.swap_apply_right _ _
    simp [simpleRescaleEntries, simpleDiagonalEntries, hL', hlr, hlr.symm]
  · have hfix : adjSwap i k = k := Equiv.swap_apply_of_ne_of_ne hL hR
    simp [simpleRescaleEntries, simpleDiagonalEntries, hfix, hL, hR]

end Counting
