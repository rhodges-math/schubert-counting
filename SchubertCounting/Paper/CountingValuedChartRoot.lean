module

public import SchubertCounting.Paper.CountingSpanUpperCompat

/-! # The rank-one upper factorization of a lower shear -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- An off-diagonal shear as a unit with the opposite shear as inverse. -/
def shearMatrixUnit {i j : Fin n} (h : i ≠ j) (x : K) :
    (Matrix (Fin n) (Fin n) K)ˣ :=
  ⟨shear i j x, shear i j (-x), by rw [shear_mul_shear h, add_neg_cancel, shear_zero],
    by rw [shear_mul_shear h, neg_add_cancel, shear_zero]⟩

/-- The upper shear on a simple root. -/
def simpleUpperUnit (i : Fin (n - 1)) (q : K) : (Matrix (Fin n) (Fin n) K)ˣ :=
  shearMatrixUnit (letterLeft_ne_letterRight i) q

/-- The lower shear on a simple root. -/
def simpleLowerUnit (i : Fin (n - 1)) (q : K) : (Matrix (Fin n) (Fin n) K)ˣ :=
  shearMatrixUnit (letterLeft_ne_letterRight i).symm q

/-- The diagonal entries in the rank-one factorization are the signed reciprocal and the
original parameter at the simple root positions. -/
def simpleDiagonalEntries (i : Fin (n - 1)) (q : K) (k : Fin n) : K :=
  if k = letterLeft i then -q⁻¹ else if k = letterRight i then q else 1

/-- The diagonal unit in the upper factorization of a lower simple shear. -/
def simpleDiagonalUnit (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) : (Matrix (Fin n) (Fin n) K)ˣ :=
  upperDiagonalUnit (simpleDiagonalEntries i q) fun k => by
    unfold simpleDiagonalEntries
    split_ifs
    · exact neg_ne_zero.mpr (inv_ne_zero hq)
    · exact hq
    · exact one_ne_zero

/-- The diagonal factor belongs to the diagonal subgroup. -/
theorem simpleDiagonalUnit_isDiag (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    IsDiagUnit (simpleDiagonalUnit i hq).val := by
  refine ⟨fun _ _ h => diagonal_apply_ne _ h, fun k => ?_⟩
  change IsUnit (diagonal (simpleDiagonalEntries i q) k k)
  rw [diagonal_apply_eq]
  apply isUnit_iff_ne_zero.mpr
  unfold simpleDiagonalEntries
  split_ifs
  · exact neg_ne_zero.mpr (inv_ne_zero hq)
  · exact hq
  · exact one_ne_zero

/-- The upper shear is upper unitriangular. -/
theorem simpleUpperUnit_upperUni (i : Fin (n - 1)) (q : K) :
    IsUpperUni (simpleUpperUnit i q).val := by
  have hi : letterLeft i < letterRight i := by simp [letterLeft, letterRight, Fin.lt_def]
  refine ⟨(inUpperBorel_shear hi q).1, fun k => ?_⟩
  change shear (letterLeft i) (letterRight i) q k k = 1
  rw [shear, Matrix.add_apply, Matrix.one_apply_eq, single_apply, ite_eq_right, add_zero]
  rintro ⟨hL, hR⟩
  exact (letterLeft_ne_letterRight i) (hL.trans hR.symm)

/-- The lower shear is the upper shear conjugated by the adjacent swap. -/
theorem simpleLowerUnit_conj (i : Fin (n - 1)) (q : K) :
    simpleLowerUnit i q =
      permMatrixUnit K n (adjSwap i) * simpleUpperUnit i q * permMatrixUnit K n (adjSwap i) := by
  apply Units.ext
  change shear (letterRight i) (letterLeft i) q =
    permBlock (adjSwap i) * shear (letterLeft i) (letterRight i) q * permBlock (adjSwap i)
  rw [permBlock_mul_shear]
  have hL : adjSwap i (letterLeft i) = letterRight i := Equiv.swap_apply_left _ _
  have hR : adjSwap i (letterRight i) = letterLeft i := Equiv.swap_apply_right _ _
  rw [hL, hR, Matrix.mul_assoc, permBlock_adjSwap_mul_self, Matrix.mul_one]

/-- The upper factorization of a nonzero lower simple shear. -/
theorem simpleLowerUnit_factor (i : Fin (n - 1)) {q : K} (hq : q ≠ 0) :
    simpleLowerUnit i q = simpleUpperUnit i q⁻¹ * simpleDiagonalUnit i hq *
      permMatrixUnit K n (adjSwap i) * simpleUpperUnit i q⁻¹ := by
  apply Units.ext
  let l := letterLeft i
  let r := letterRight i
  let x := shear l r q⁻¹
  let D := diagonal (simpleDiagonalEntries i q)
  let P : Matrix (Fin n) (Fin n) K := permBlock (adjSwap i)
  change shear r l q = x * D * P * x
  ext a b
  have hmul : (x * D * P * x) a b = (x * D * P) a b +
      if b = r then (x * D * P) a l * q⁻¹ else 0 := by
    rw [show x = 1 + single l r q⁻¹ from rfl, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
    congr 1
    split_ifs with h
    · subst b
      exact mul_single_apply_same ..
    · exact mul_single_apply_of_ne (hbj := h) ..
  have hlr : l ≠ r := letterLeft_ne_letterRight i
  have hL : adjSwap i l = r := Equiv.swap_apply_left _ _
  have hR : adjSwap i r = l := Equiv.swap_apply_right _ _
  have hentry (c : Fin n) : (x * D * P) a c =
      x a (adjSwap i c) * simpleDiagonalEntries i q (adjSwap i c) := by
    change (x * D * permBlock (adjSwap i) : Matrix (Fin n) (Fin n) K) a c = _
    rw [mul_permBlock_apply, Matrix.mul_diagonal]
  rw [hmul, hentry, hentry, hL]
  have hdl : simpleDiagonalEntries i q l = -q⁻¹ := by simp [simpleDiagonalEntries, l]
  have hdr : simpleDiagonalEntries i q r = q := by simp [simpleDiagonalEntries, r, l, hlr.symm]
  by_cases hbL : b = l
  · subst b
    by_cases haL : a = l
    · subst a
      simp_all [x, shear, Matrix.one_apply, single_apply]
      exact fun e => hlr e.symm
    by_cases haR : a = r
    · subst a
      simp_all [x, shear, Matrix.one_apply]
    · have hLa : l ≠ a := fun e => haL e.symm
      have hRa : r ≠ a := fun e => haR e.symm
      simp_all [x, shear, Matrix.one_apply]
  by_cases hbR : b = r
  · subst b
    by_cases haL : a = l
    · subst a
      simp_all [x, shear, Matrix.one_apply, single_apply]
    by_cases haR : a = r
    · subst a
      simp_all [x, shear, Matrix.one_apply]
    · have hLa : l ≠ a := fun e => haL e.symm
      have hRa : r ≠ a := fun e => haR e.symm
      simp_all [x, shear, Matrix.one_apply]
  · have hb : adjSwap i b = b := Equiv.swap_apply_of_ne_of_ne hbL hbR
    have hdb : simpleDiagonalEntries i q b = 1 := by
      simp [simpleDiagonalEntries, hbL, hbR, l, r]
    rw [hb, hdb, mul_one, ite_eq_right hbR, add_zero]
    change shear r l q a b = shear l r q⁻¹ a b
    simp only [shear, Matrix.add_apply, single_apply]
    rw [ite_eq_right (fun h => hbL h.2.symm), ite_eq_right (fun h => hbR h.2.symm)]

end Counting
