module

public import SchubertCounting.Paper.CountingPerturbFactorLDU
public import SchubertCounting.Paper.CountingFormulaSpace
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Factoring the permutation pivot chart into opposite triangular frames -/

@[expose] public section

namespace Counting

open Matrix
open scoped Matrix

noncomputable section

variable {A : Type*} [CommRing A] {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "Rev" => (Fin.revPerm : Equiv.Perm (Fin n))
local notation "P" => (permBlock Rev : Mat A)

/-- Reordering distinct simultaneous row and column indices makes a principal
submatrix of a lower unitriangular matrix lower unitriangular again. -/
theorem det_submatrix_isLowerUni (L : Mat A) (hL : IsLowerUni L)
    {r : ℕ} (e : Fin r → Fin n) (he : Function.Injective e) :
    (L.submatrix e e).det = 1 := by
  let σ := Tuple.sort e
  have hσ : StrictMono (e ∘ σ) :=
      (Tuple.monotone_sort e).strictMono_of_injective (he.comp σ.injective)
  rw [← Matrix.det_submatrix_equiv_self σ (L.submatrix e e)]
  have hTri : ((L.submatrix e e).submatrix σ σ).IsLowerTriangular := by
    intro i j hij
    exact hL.1 _ _ (hσ (show i < j from hij))
  rw [Matrix.det_of_isLowerTriangular _ hTri]
  exact Finset.prod_eq_one fun i _ => hL.2 (e (σ i))

/-- Every leading principal square of a conjugated lower unitriangular matrix
is invertible, independently of the permutation used for conjugation. -/
theorem isUnit_principal_permConj (z : Equiv.Perm (Fin n)) (L : Mat A) (hL : IsLowerUni L)
    (r : ℕ) (hr : r ≤ n) :
    IsUnit ((permBlock z * L * permBlock z.symm).submatrix (Fin.castLE hr) (Fin.castLE hr)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hSub : (permBlock z * L * permBlock z.symm).submatrix (Fin.castLE hr) (Fin.castLE hr) =
      L.submatrix (z.symm ∘ Fin.castLE hr) (z.symm ∘ Fin.castLE hr) := by
    ext i j
    rw [Matrix.submatrix_apply, mul_permBlock_apply, permBlock_mul_apply, Matrix.submatrix_apply]
    rfl
  rw [hSub, det_submatrix_isLowerUni L hL _ (z.symm.injective.comp (Fin.castLE_injective hr))]
  exact isUnit_one

/-- A permutation pivot-chart frame is a product of an upper Borel matrix and
a frame in the corresponding opposite cell, over any commutative ring. -/
theorem pivotFrame_upper_mul_lower (z : Equiv.Perm (Fin n)) (L : Mat A) (hL : IsLowerUni L) :
    ∃ b X : Mat A, InUpperBorel b ∧ IsLowerUni X ∧ permBlock z * L = b * X * permBlock z := by
  let S := permBlock z * L * permBlock z.symm
  let M := P * S * P
  have hM : M = permBlock (Rev * z) * L * permBlock (Rev * z).symm := by
    have hLeft : P * (permBlock z : Mat A) = permBlock (Rev * z) := permBlock_mul _ _
    have hRight : (permBlock z.symm : Mat A) * P = permBlock (Rev * z).symm := by
      rw [permBlock_mul, ← Equiv.Perm.inv_def (Rev * z), _root_.mul_inv_rev,
        Equiv.Perm.inv_def z, Equiv.Perm.inv_def Rev, Fin.revPerm_symm]
    calc
      M = (P * permBlock z) * L * (permBlock z.symm * P) := by simp only [M, S, Matrix.mul_assoc]
      _ = permBlock (Rev * z) * L * permBlock (Rev * z).symm := by rw [hLeft, hRight]
  obtain ⟨L', D, V, hL', hD, hV, hMfac⟩ := exists_lowerDiagUpper M
    (by rw [hM]; exact isUnit_principal_permConj _ L hL)
  let b := P * (L' * D) * P
  let X := P * V * P
  have hDLower : ∀ i j : Fin n, i < j → D i j = 0 := fun i j h => hD.1 i j h.ne
  have hLower : ∀ i j : Fin n, i < j → (L' * D) i j = 0 := lower_mul hL'.1 hDLower
  have hb : InUpperBorel b := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · change (P * (L' * D) * P) i j = 0
      rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm]
      exact hLower _ _ (Fin.rev_lt_rev.mpr hij)
    · change IsUnit ((P * (L' * D) * P) i i)
      rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm, lower_mul_diag hL'.1 hDLower,
        hL'.2, one_mul]
      exact hD.2 _
  have hx : IsLowerUni X := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · change (P * V * P) i j = 0
      rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm]
      exact hV.1 _ _ (Fin.rev_lt_rev.mpr hij)
    · change (P * V * P) i i = 1
      rw [permBlock_mul_mul_permBlock_apply, Fin.revPerm_symm, hV.2]
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have hMS : P * M * P = S := by
    calc
      P * M * P = (P * P) * S * (P * P) := by simp only [M, Matrix.mul_assoc]
      _ = S := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
  have hBX : b * X = S := by
    calc
      b * X = P * (L' * D) * (P * P) * V * P := by simp only [b, X, Matrix.mul_assoc]
      _ = P * M * P := by rw [hPP, Matrix.mul_one, Matrix.mul_assoc P (L' * D) V, ← hMfac]
      _ = S := hMS
  refine ⟨b, X, hb, hx, ?_⟩
  rw [hBX]
  change permBlock z * L = ((permBlock z * L) * permBlock z.symm) * permBlock z
  rw [Matrix.mul_assoc (permBlock z * L), permBlock_mul, ← Equiv.Perm.inv_def,
    inv_mul_cancel, permBlock_one, Matrix.mul_one]

end

end Counting
