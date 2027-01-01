module

public import SchubertCounting.Paper.CountingGenericCountSchemeCells

/-! # Affine equations for distinct normalized intersection flags -/

@[expose] public section

namespace Counting

open FlagVarieties SchubertIntersections Matrix
open scoped Matrix

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n)
local notation "α" u => (Fin.revPerm * u)

/-- Ordered pairs of distinct entries in an enumeration of flags. -/
abbrev PairDistinctIndex (m : ℕ) := {ij : Fin m × Fin m // ij.1 ≠ ij.2}

/-- Coordinates of a tuple of flags in the three affine Schubert cells, the
right upper frame changes, and witnesses for pairwise distinct first flags. -/
inductive PairIncidenceVar (u v w : Equiv.Perm (Fin n)) (m : ℕ)
  | first (i : Fin m) (j : CellIndex (α u))
  | second (i : Fin m) (j : CellIndex (α v))
  | opposite (i : Fin m) (j : CellIndex w)
  | secondChange (i : Fin m) (r c : Fin n)
  | oppositeChange (i : Fin m) (r c : Fin n)
  | distinct (ij : PairDistinctIndex m) (e : CellIndex (α u))
  deriving DecidableEq, Fintype

/-- Equations comparing the first flag to the two translated flags, together
with one equation for each distinctness condition. -/
inductive PairIncidenceRow (n m : ℕ)
  | second (i : Fin m) (r c : Fin n)
  | opposite (i : Fin m) (r c : Fin n)
  | distinct (ij : PairDistinctIndex m)
  deriving DecidableEq, Fintype

/-- Retain the on- and above-diagonal entries of a matrix. -/
def incidenceUpper {R : Type*} [Zero R] (M : Mat R) : Mat R :=
  fun i j => if i ≤ j then M i j else 0

/-- The upper part of a matrix is upper triangular. -/
theorem incidenceUpper_isUpperTriangular {R : Type*} [Zero R] (M : Mat R) :
    (incidenceUpper M).IsUpperTriangular :=
  fun _ _ h => ite_eq_right (not_le_of_gt h)

/-- An upper triangular matrix is its own upper part. -/
theorem incidenceUpper_eq_of_isUpperTriangular {R : Type*} [Zero R] {M : Mat R}
    (h : M.IsUpperTriangular) : incidenceUpper M = M := by
  ext i j
  by_cases hi : i ≤ j
  · exact ite_eq_left hi
  · rw [incidenceUpper, ite_eq_right hi, h (lt_of_not_ge hi)]

variable (u v w : Equiv.Perm (Fin n)) (m : ℕ)

/-- The affine equations with variables specialized to a coefficient ring. -/
def pairIncidenceEval {R : Type} [CommRing R] (T : Mat R)
    (q : PairIncidenceVar u v w m → R) : PairIncidenceRow n m → R
  | .second i r c =>
      (T * cellMatrix (α v) (fun e => q (.second i e)) -
        cellMatrix (α u) (fun e => q (.first i e)) *
          incidenceUpper (fun j l => q (.secondChange i j l))) r c
  | .opposite i r c =>
      ((permBlock Fin.revPerm : Mat R) * cellMatrix w (fun e => q (.opposite i e)) -
        cellMatrix (α u) (fun e => q (.first i e)) *
          incidenceUpper (fun j l => q (.oppositeChange i j l))) r c
  | .distinct ij =>
      (∑ e, q (.distinct ij e) * (q (.first ij.val.1 e) - q (.first ij.val.2 e))) - 1

variable {K : Type} [Field K]

/-- The reversal permutation frame has invertible determinant over every field. -/
theorem reversalFrame_det_isUnit :
    IsUnit (permBlock (Fin.revPerm : Equiv.Perm (Fin n)) : Mat K).det :=
  Matrix.isUnit_det_of_left_inverse (B := permBlock Fin.revPerm) permBlock_rev_mul_self

/-- First-cell coordinates of flags belonging to the two other normalized cells. -/
abbrev RichardsonFirstCell (T : Mat K) (hT : IsUnit T.det) :=
  {x : CellIndex (α u) → K //
    InTranslatedSchubertCell T (cellMatrix (α u) x) hT (cellMatrix_isUnit_det (α u) x) (α v) ∧
    InTranslatedSchubertCell (permBlock Fin.revPerm) (cellMatrix (α u) x) reversalFrame_det_isUnit
      (cellMatrix_isUnit_det (α u) x) w}

private theorem cell_frame_change (G H : Mat K) (hG : IsUnit G.det) (hH : IsUnit H.det)
    (d : Equiv.Perm (Fin n)) :
    InTranslatedSchubertCell G H hG hH d ↔
      ∃ (x : CellIndex d → K) (B : Mat K), B.IsUpperTriangular ∧
        G * cellMatrix d x = H * B := by
  constructor
  · rintro ⟨x, hx⟩
    have hGC : IsUnit (G * cellMatrix d x).det := by
      rw [Matrix.det_mul]
      exact hG.mul (cellMatrix_isUnit_det d x)
    obtain ⟨B, hB, hEq⟩ := upper_change_of_same_matrixFlag hH hGC hx
    exact ⟨x, B, hB.1, hEq⟩
  · rintro ⟨x, B, hB, h⟩
    have hGC : IsUnit (G * cellMatrix d x).det := by
      rw [Matrix.det_mul]
      exact hG.mul (cellMatrix_isUnit_det d x)
    have hHB : IsUnit (H * B).det := h ▸ hGC
    have hbdet : IsUnit B.det := isUnit_of_mul_isUnit_right (by rwa [← Matrix.det_mul])
    exact ⟨x, ((matrixFlag_congr' h (hg := hGC) (hg' := hHB)).trans
      (matrixFlag_mul_of_upper H B hH hHB hbdet hB)).symm⟩

private theorem exists_distinct_coefficient {ι : Type*} [Fintype ι] {x y : ι → K} (h : x ≠ y) :
    ∃ s : ι → K, ∑ i, s i * (x i - y i) = 1 := by
  classical
  have h' : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  obtain ⟨i, hi⟩ := h'
  refine ⟨fun j => if j = i then (x i - y i)⁻¹ else 0, ?_⟩
  rw [Finset.sum_eq_single i]
  · simp [sub_ne_zero.mpr hi]
  · intro j _ hj
    simp [hj]
  · simp

/-- The incidence equations admit a solution exactly when the normalized
intersection has at least the given number of distinct first-cell flags. -/
theorem exists_pairIncidenceEval_zero_iff (T : Mat K) (hT : IsUnit T.det) :
    (∃ q, ∀ e, pairIncidenceEval u v w m T q e = 0) ↔
      Nonempty (Fin m ↪ RichardsonFirstCell u v w T hT) := by
  classical
  let First := RichardsonFirstCell u v w T hT
  constructor
  · rintro ⟨q, hq⟩
    let x (i : Fin m) (e : CellIndex (α u)) := q (.first i e)
    have hSecond (i : Fin m) :
        InTranslatedSchubertCell T (cellMatrix (α u) (x i)) hT
          (cellMatrix_isUnit_det (α u) (x i)) (α v) := by
      apply (cell_frame_change _ _ _ _ _).mpr
      refine ⟨fun e => q (.second i e), incidenceUpper (fun j l => q (.secondChange i j l)),
        incidenceUpper_isUpperTriangular _, ?_⟩
      ext j l
      exact sub_eq_zero.mp (hq (.second i j l))
    have hOpposite (i : Fin m) :
        InTranslatedSchubertCell (permBlock Fin.revPerm)
            (cellMatrix (α u) (x i)) reversalFrame_det_isUnit
          (cellMatrix_isUnit_det (α u) (x i)) w := by
      apply (cell_frame_change _ _ _ _ _).mpr
      refine ⟨fun e => q (.opposite i e), incidenceUpper (fun j l => q (.oppositeChange i j l)),
        incidenceUpper_isUpperTriangular _, ?_⟩
      ext j l
      exact sub_eq_zero.mp (hq (.opposite i j l))
    let f (i : Fin m) : First := ⟨x i, hSecond i, hOpposite i⟩
    refine ⟨⟨f, fun i j h => ?_⟩⟩
    by_contra hn
    let ij : PairDistinctIndex m := ⟨(i, j), hn⟩
    have he (e : CellIndex (α u)) : q (.first i e) = q (.first j e) :=
      congrFun (congrArg Subtype.val h) e
    have hd := hq (.distinct ij)
    change (∑ e, q (.distinct ij e) * (q (.first i e) - q (.first j e))) - 1 = 0 at hd
    simp [he] at hd
  · rintro ⟨f⟩
    let x (i : Fin m) := (f i).val
    have hSecond (i : Fin m) := (cell_frame_change _ _ _ _ _).mp (f i).property.1
    have hOpposite (i : Fin m) := (cell_frame_change _ _ _ _ _).mp (f i).property.2
    choose y B hB hSecond using hSecond
    choose z C hC hOpposite using hOpposite
    have hDistinct (ij : PairDistinctIndex m) : x ij.val.1 ≠ x ij.val.2 := fun h =>
      ij.property (f.injective (Subtype.ext h))
    choose s hs using fun ij => exists_distinct_coefficient (hDistinct ij)
    let q : PairIncidenceVar u v w m → K
      | .first i e => x i e
      | .second i e => y i e
      | .opposite i e => z i e
      | .secondChange i j l => B i j l
      | .oppositeChange i j l => C i j l
      | .distinct ij e => s ij e
    refine ⟨q, fun e => ?_⟩
    cases e with
    | second i j l =>
      change (T * cellMatrix (α v) (y i) - cellMatrix (α u) (x i) * incidenceUpper (B i)) j l = 0
      rw [incidenceUpper_eq_of_isUpperTriangular (hB i), hSecond i, sub_self, Matrix.zero_apply]
    | opposite i j l =>
      change ((permBlock Fin.revPerm : Mat K) * cellMatrix w (z i) - cellMatrix (α u) (x i) *
          incidenceUpper (C i)) j l = 0
      rw [incidenceUpper_eq_of_isUpperTriangular (hC i), hOpposite i, sub_self, Matrix.zero_apply]
    | distinct ij =>
      change (∑ e, s ij e * (x ij.val.1 e - x ij.val.2 e)) - 1 = 0
      rw [hs ij, sub_self]

end Counting

