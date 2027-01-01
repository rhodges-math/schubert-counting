module

public import SchubertCounting.Paper.CountingTriangleLatticeTargetMinors
public import SchubertCounting.Paper.CountingTriangleLatticeGlobal

/-! # Every pivot in a row-reordered Monge target has a value in its integral lattice -/

@[expose] public section

namespace Counting

open Matrix Finset BruhatIntervals.TypeA

variable {m : ℕ} {K Γ V : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

private theorem leadingPivotSquare_mul_of_upper {s : ℕ} (hs : s ≤ m + 1)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hB : IsUpper B) :
    leadingPivotSquare (A * B) s hs = leadingPivotSquare A s hs * leadingPivotSquare B s hs := by
  have h := prefixCols_mul_upper A B hB s hs
  exact Matrix.ext fun i j => congrFun (congrFun h (Fin.castLE hs i)) j

private theorem leadingPivotSquare_lowerUni_det {s : ℕ} (hs : s ≤ m + 1)
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hA : IsLowerUni A) :
    (leadingPivotSquare A s hs).det = 1 := by
  have hTri : (leadingPivotSquare A s hs).IsLowerTriangular := fun i j hij =>
    hA.1 _ _ (show i.val < j.val from hij)
  rw [det_of_isLowerTriangular _ hTri]
  exact Finset.prod_eq_one fun i _ => hA.2 _

/-- A leading principal flag of invertible minors forces the Bruhat pivot
permutation to be the identity. -/
private theorem LowerBruhatForm.perm_eq_one_of_leading {A : U} (F : LowerBruhatForm A)
    (hDet : ∀ s, ∀ hs : s ≤ m + 1, (leadingPivotSquare A.val s hs).det ≠ 0) : F.perm = 1 := by
  have hle (i : Fin (m + 1)) : (F.perm i).val ≤ i.val := by
    have h :=
      (F.leading_logDet (0 : Derivation K K K) i.isLt (hDet (i.val + 1) i.isLt)).1 (Fin.last i.val)
    have hi : Fin.castLE i.isLt (Fin.last i.val) = i := Fin.ext rfl
    rw [hi] at h
    exact Nat.lt_succ_iff.mp h
  apply Equiv.ext
  intro i
  apply Fin.ext
  change (F.perm i).val = i.val
  by_contra he
  have hlt : (F.perm i).val < i.val := lt_of_le_of_ne (hle i) he
  have hs : (∑ j, (F.perm j).val) < ∑ j : Fin (m + 1), j.val :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩
  exact hs.ne (Equiv.sum_comp F.perm (fun j : Fin (m + 1) => j.val))

/-- Every pivot valuation in every row order belongs to the original target
lattice. The pivot is the difference of two consecutive leading determinant values. -/
theorem monge_orderedPivotValues_mem_target (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (hT : IsMongeTarget ν A.val) (ρ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    orderedPivotValues ν ψ A ρ i ∈ AddSubgroup.closure
      (Set.range (fun e : LowerPos (m + 1) => ψ (val0 ν (A.val e.row e.col)))) := by
  let B := (permMatrixUnit K (m + 1) ρ)⁻¹ * A
  let S := AddSubgroup.closure
    (Set.range (fun e : LowerPos (m + 1) => ψ (val0 ν (A.val e.row e.col))))
  let d (s : ℕ) (hs : s ≤ m + 1) := (leadingPivotSquare B.val s hs).det
  have hMinor (s : ℕ) (hs : s ≤ m + 1) : d s hs ≠ 0 ∧ ψ (val0 ν (d s hs)) ∈ S :=
    monge_reordered_leadingMinor_value_mem ν ψ A hT ρ s hs
  obtain ⟨F⟩ := exists_lowerBruhatForm B
  have hPerm : F.perm = 1 := F.perm_eq_one_of_leading (fun s hs => (hMinor s hs).1)
  have hB : B.val = F.lower.val * F.upper.val := by
    have h := congrArg Units.val F.factor_eq
    change B.val = F.lower.val * permBlock F.perm * F.upper.val at h
    rw [hPerm, permBlock_one, Matrix.mul_one] at h
    exact h
  have hDet (s : ℕ) (hs : s ≤ m + 1) :
      d s hs = ∏ j : Fin s, F.upper.val (Fin.castLE hs j) (Fin.castLE hs j) := by
    change (leadingPivotSquare B.val s hs).det = _
    have hTri : (leadingPivotSquare F.upper.val s hs).IsUpperTriangular := fun i j hij =>
      F.upperBorel.1 _ _ (show j.val < i.val from hij)
    rw [hB, leadingPivotSquare_mul_of_upper hs _ _ F.upperBorel.1, Matrix.det_mul,
      leadingPivotSquare_lowerUni_det hs F.lowerUni, one_mul, Matrix.det_of_isUpperTriangular hTri]
    rfl
  let j := ρ.symm i
  let hj : j.val + 1 ≤ m + 1 := j.isLt
  let hj₀ : j.val ≤ m + 1 := j.isLt.le
  have hDiag : d (j.val + 1) hj = d j.val hj₀ * F.upper.val j j := by
    rw [hDet, hDet, Fin.prod_univ_castSucc]
    rfl
  have hNZ : F.upper.val j j ≠ 0 := (F.upperBorel.2 j).ne_zero
  have hVal : ψ (val0 ν (F.upper.val j j)) =
      ψ (val0 ν (d (j.val + 1) hj)) - ψ (val0 ν (d j.val hj₀)) := by
    rw [hDiag, val0_mul ν (hMinor j.val hj₀).1 hNZ, map_add, add_sub_cancel_left]
  change matrixPivotValues ν ψ B j ∈ S
  rw [matrixPivotValues_eq ν ψ F]
  change ψ (val0 ν (F.upper.val (F.perm.symm j) (F.perm.symm j))) ∈ S
  rw [hPerm]
  change ψ (val0 ν (F.upper.val j j)) ∈ S
  rw [hVal]
  exact S.sub_mem (hMinor (j.val + 1) hj).2 (hMinor j.val hj₀).2

end Counting
