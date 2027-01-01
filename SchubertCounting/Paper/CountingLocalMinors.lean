module

public import SchubertCounting.Paper.CountingGenericThirdChart

/-!
# The factorization (4.3) at a target with independent entries

The factorization (4.3) `g = U P_{w₀} τ V` of the target exists when the bottom left square minors
of `g` are nonzero. For a lower triangular `g` whose entries are algebraically independent, each
such minor is a nonzero polynomial in the entries, as its value at the lower `0/1` matrix with
ones at the positions `(n - j + i, i)` is `1` (`exists_factor_of_indep`).
-/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {n : ℕ}

/-- The lower triangular matrix of the variables `X_e`, `e` a lower position. -/
noncomputable def lowerVarMat (k : Type*) [CommRing k] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (LowerPos n) k) :=
  Matrix.of fun r c => if h : c ≤ r then X (LowerPos.mk r c h) else 0

/-- The values of `lowerVarMat` at a point. -/
theorem lowerVarMat_map {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (x : LowerPos n → A) : (lowerVarMat k n).map (aeval x) =
      Matrix.of fun r c => if h : c ≤ r then x (LowerPos.mk r c h) else 0 := by
  ext r c
  simp only [lowerVarMat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The lower `0/1` point with ones at the positions `(n - j + i, i)`. -/
def lowerPoint (k : Type*) [Field k] (n j : ℕ) (e : LowerPos n) : k :=
  if e.row.val = e.col.val + (n - j) then 1 else 0

/-- The bottom left `j × j` block of the matrix of `lowerPoint` is `1`. -/
theorem pointMinor_eq_one (k : Type*) [Field k] {j : ℕ} (hj : j ≤ n) :
    (Matrix.of fun r c : Fin n => if h : c ≤ r then lowerPoint k n j (LowerPos.mk r c h)
      else 0).submatrix (botRows j hj) (leftCols j hj) = 1 := by
  ext r c
  simp only [lowerPoint, Matrix.submatrix_apply, Matrix.of_apply, botRows, leftCols,
    LowerPos.row_mk, LowerPos.col_mk, Matrix.one_apply, Fin.ext_iff, Fin.le_def]
  split_ifs <;> simp_all <;> omega

/-- **The bottom left minors of a target with independent entries are nonzero.** -/
theorem bottomLeftMinor_ne_zero_of_indep {k K : Type*} [Field k] [Field K] [Algebra k K]
    {T : Matrix (Fin n) (Fin n) K} (hTl : ∀ r c, r < c → T r c = 0)
    (hind : AlgebraicIndependent k fun e : LowerPos n => T e.row e.col) (j : ℕ) (hj : j ≤ n) :
    bottomLeftMinor T j hj ≠ 0 := by
  set P := ((lowerVarMat k n).submatrix (botRows j hj) (leftCols j hj)).det
  have hT : T = (lowerVarMat k n).map (aeval fun e : LowerPos n => T e.row e.col) := by
    rw [lowerVarMat_map]
    ext r c
    simp only [Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact hTl r c (not_le.1 h)
  have hval : ∀ x : LowerPos n → K, aeval x P = (((lowerVarMat k n).map (aeval x)).submatrix
      (botRows j hj) (leftCols j hj)).det := fun x => by
    rw [show aeval x P = (aeval x : MvPolynomial (LowerPos n) k →ₐ[k] K).toRingHom P from rfl,
      RingHom.map_det]
    rfl
  have hval' : ∀ x : LowerPos n → k, aeval x P = (((lowerVarMat k n).map (aeval x)).submatrix
      (botRows j hj) (leftCols j hj)).det := fun x => by
    rw [show aeval x P = (aeval x : MvPolynomial (LowerPos n) k →ₐ[k] k).toRingHom P from rfl,
      RingHom.map_det]
    rfl
  intro h0
  have hP : P = 0 := by
    have : aeval (fun e : LowerPos n => T e.row e.col) P = 0 := by
      rw [hval, ← hT]; exact h0
    exact (injective_iff_map_eq_zero _).1 hind P this
  have := hval' (lowerPoint k n j)
  rw [hP, map_zero, lowerVarMat_map, pointMinor_eq_one k hj, Matrix.det_one] at this
  exact zero_ne_one this

/-- **The factorization (4.3) of a target with independent entries.** -/
theorem exists_factor_of_indep {k K : Type*} [Field k] [Field K] [Algebra k K]
    {T : Matrix (Fin n) (Fin n) K} (hTl : ∀ r c, r < c → T r c = 0)
    (hind : AlgebraicIndependent k fun e : LowerPos n => T e.row e.col) :
    ∃ U τ V : Matrix (Fin n) (Fin n) K, IsUpperUni U ∧ IsDiagUnit τ ∧ IsUpperUni V ∧
      T = U * permBlock Fin.revPerm * τ * V :=
  exists_thirdFlag_factor T fun j hj => bottomLeftMinor_ne_zero_of_indep hTl hind j hj

end Counting
