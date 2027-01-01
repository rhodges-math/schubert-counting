module

public import SchubertCounting.Paper.CountingFullDifferentialPivotValues
public import SchubertCounting.Paper.CountingChartsSolve
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Intrinsic logarithmic pivots from consecutive leading determinants -/

@[expose] public section

namespace Counting

open Matrix FullDifferential

variable {m : ℕ} {k K V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module K V] [Module k V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- A leading square, with both restrictions in the original coordinate order. -/
def leadingPivotSquare (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (s : ℕ) (hs : s ≤ m + 1) : Matrix (Fin s) (Fin s) K :=
  A.submatrix (Fin.castLE hs) (Fin.castLE hs)

private theorem leadingPivotSquare_mul_upper {s : ℕ} (hs : s ≤ m + 1)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hB : IsUpper B) :
    leadingPivotSquare (A * B) s hs = leadingPivotSquare A s hs * leadingPivotSquare B s hs := by
  have h := prefixCols_mul_upper A B hB s hs
  refine Matrix.ext fun i j => ?_
  exact congrFun (congrFun h (Fin.castLE hs i)) j

private theorem leadingPivotSquare_mul_lower {s : ℕ} (hs : s ≤ m + 1)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hA : ∀ i j, i < j → A i j = 0) :
    leadingPivotSquare (A * B) s hs = leadingPivotSquare A s hs * leadingPivotSquare B s hs := by
  have h := leadingPivotSquare_mul_upper hs Bᵀ Aᵀ (fun i j hij => hA j i hij)
  simpa only [leadingPivotSquare, transpose_submatrix, transpose_transpose,
    transpose_mul] using congrArg Matrix.transpose h

private theorem logDerivative_finset_prod (D : Derivation k K V)
    {ι : Type*} (s : Finset ι) (a : ι → K) (ha : ∀ i ∈ s, a i ≠ 0) :
    logDerivative D (∏ i ∈ s, a i) = ∑ i ∈ s, logDerivative D (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hRest (j) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        logDerivative_mul D (ha i (Finset.mem_insert_self _ _))
            (Finset.prod_ne_zero_iff.mpr hRest), ih hRest]

/-- A nonzero leading determinant forces the pivot permutation to preserve that prefix.
The logarithmic determinant is the sum of the upper tail pivot differentials there. -/
theorem LowerBruhatForm.leading_logDet {A : U} (F : LowerBruhatForm A)
    (D : Derivation k K V) {s : ℕ} (hs : s ≤ m + 1)
    (hDet : (leadingPivotSquare A.val s hs).det ≠ 0) :
    (∀ i : Fin s, (F.perm (Fin.castLE hs i)).val < s) ∧
      logDerivative D (leadingPivotSquare A.val s hs).det =
        ∑ i : Fin s, logDerivative D (F.upper.val (Fin.castLE hs i) (Fin.castLE hs i)) := by
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) K := permBlock F.perm
  let Q := leadingPivotSquare P s hs
  let T := leadingPivotSquare F.upper.val s hs
  have hF : A.val = F.lower.val * P * F.upper.val := congrArg Units.val F.factor_eq
  have hLead : leadingPivotSquare A.val s hs =
      leadingPivotSquare F.lower.val s hs * Q * T := by
    rw [hF, leadingPivotSquare_mul_upper hs _ _ F.upperBorel.1,
        leadingPivotSquare_mul_lower hs _ _ F.lowerUni.1]
  have hLower : (leadingPivotSquare F.lower.val s hs).det = 1 := by
    have hTri : (leadingPivotSquare F.lower.val s hs).IsLowerTriangular := fun i j hij =>
      F.lowerUni.1 _ _ (show i.val < j.val from hij)
    rw [det_of_isLowerTriangular _ hTri]
    exact Finset.prod_eq_one fun i _ => F.lowerUni.2 _
  have hD : (leadingPivotSquare A.val s hs).det = Q.det * T.det := by
    rw [hLead, det_mul, det_mul, hLower, one_mul]
  have hUnitQ : Q.det ≠ 0 := (mul_ne_zero_iff.mp (hD ▸ hDet)).1
  have hUnitT : T.det ≠ 0 := (mul_ne_zero_iff.mp (hD ▸ hDet)).2
  refine ⟨fun i => ?_, ?_⟩
  · by_contra hi
    apply hUnitQ
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro j
    change permBlock F.perm (Fin.castLE hs j) (Fin.castLE hs i) = (0 : K)
    rw [permBlock_apply, ite_eq_right]
    intro he
    exact hi (show (F.perm (Fin.castLE hs i)).val < s from he ▸ j.isLt)
  · let Q₀ : Matrix (Fin s) (Fin s) k :=
      Matrix.of fun i j => if Fin.castLE hs i = F.perm (Fin.castLE hs j) then 1 else 0
    have hQ₀ : Q₀.map (algebraMap k K) = Q := by
      ext i j
      change algebraMap k K (if Fin.castLE hs i = F.perm (Fin.castLE hs j) then 1 else 0) = _
      change _ = permBlock F.perm (Fin.castLE hs i) (Fin.castLE hs j)
      rw [permBlock_apply]
      split_ifs <;> simp
    have hQlog : logDerivative D Q.det = 0 := by
      have hm : algebraMap k K Q₀.det = (Q₀.map (algebraMap k K)).det :=
        (algebraMap k K).map_det Q₀
      rw [← hQ₀, ← hm, logDerivative, D.map_algebraMap, smul_zero]
    have hT : T.IsUpperTriangular := fun i j hij =>
      F.upperBorel.1 _ _ (show j.val < i.val from hij)
    rw [hD, logDerivative_mul D hUnitQ hUnitT, hQlog, zero_add, det_of_isUpperTriangular hT]
    exact logDerivative_finset_prod D _ _ (fun i _ => (F.upperBorel.2 (Fin.castLE hs i)).ne_zero)

/-- A pivot at the end of an invertible leading square is the logarithmic
differential of its determinant divided by the preceding leading determinant. -/
theorem matrixLogPivot_eq_leading_ratio (D : Derivation k K V) (A : U)
    {s : ℕ} (hs : s + 1 ≤ m + 1)
    (hS : (leadingPivotSquare A.val (s + 1) hs).det ≠ 0)
    (hP : (leadingPivotSquare A.val s (Nat.le_of_succ_le hs)).det ≠ 0) :
    matrixLogPivots D A (Fin.castLE hs (Fin.last s)) =
      logDerivative D ((leadingPivotSquare A.val (s + 1) hs).det /
        (leadingPivotSquare A.val s (Nat.le_of_succ_le hs)).det) := by
  obtain ⟨F⟩ := exists_lowerBruhatForm A
  obtain ⟨hPermS, hLS⟩ := F.leading_logDet D hs hS
  obtain ⟨hPermP, hLP⟩ := F.leading_logDet D (Nat.le_of_succ_le hs) hP
  let z := Fin.castLE hs (Fin.last s)
  have hFix : F.perm z = z := by
    have hz : (F.perm z).val < s + 1 := hPermS (Fin.last s)
    apply Fin.ext
    change (F.perm z).val = s
    by_contra hne
    have hlt : (F.perm z).val < s := by omega
    let f : Fin s → Fin s := fun i => ⟨(F.perm (Fin.castLE (Nat.le_of_succ_le hs) i)).val, hPermP i⟩
    have hf : Function.Injective f := fun i j h => (Fin.castLE_injective _) (F.perm.injective
      (Fin.ext (congrArg (fun x : Fin s => x.val) h)))
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective hf ⟨(F.perm z).val, hlt⟩
    have he : Fin.castLE (Nat.le_of_succ_le hs) j = z := F.perm.injective
      (Fin.ext (congrArg (fun x : Fin s => x.val) hj))
    have hh : j.val = s := congrArg Fin.val he
    exact j.isLt.ne hh
  have hEq : F.perm.symm z = z :=
    (congrArg F.perm.symm hFix).symm.trans (F.perm.symm_apply_apply z)
  rw [matrixLogPivots_eq D F, LowerBruhatForm.logPivots, hEq, div_eq_mul_inv,
    logDerivative_mul D hS (inv_ne_zero hP), logDerivative_inv D hP, hLS, hLP,
        Fin.sum_univ_castSucc]
  simp only [Fin.castLE_castSucc]
  abel

end Counting
