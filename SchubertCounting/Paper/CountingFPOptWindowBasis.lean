module

public import SchubertCounting.Paper.CountingFPOptWindowBasisRows
public import SchubertCounting.Paper.CountingDigitsStrict

/-!
# Recovering strictly normalized bases from window pivots

For each coordinate, lift the reduced column at the first pivot by filling other degrees with
zero. The lifted columns realize the least orders in the lattice and have no coefficients
at or above the later-coordinate pivots. Dividing by their diagonal powers gives the strictly
normalized basis of the lattice.
-/

@[expose] public section

namespace Counting.OptFP

open Matrix SkewFields

variable {D : Type} [DivisionRing D] {s l : ℕ} {J : Type*} [Fintype J]

private theorem coeffL_winLift (z : Win D s l) (i : Fin s) (a : ℤ) :
    coeffL (winLift l z i) a =
      if h : -(l : ℤ) ≤ a ∧ a < l then z (i, ⟨(a + l).toNat, by omega⟩) else 0 := by
  split_ifs with h
  · let t : Fin (2 * l) := ⟨(a + l).toNat, by omega⟩
    have ht : (t : ℤ) - l = a := by
      change (((a + l).toNat : ℕ) : ℤ) - l = a
      omega
    have e := congrFun (winVec_winLift l z).1 (i, t)
    rw [winVec_apply, ht] at e
    exact e
  · simp only [winLift, coeffL_sum, coeffL_C_mul, coeffL_piPow, mul_ite, mul_one, mul_zero]
    refine Finset.sum_eq_zero fun t _ => ite_eq_right_iff.mpr (fun he => ?_)
    have := t.isLt
    exact False.elim (h (by omega))

/-- The order of a pivot at slot `p` within the window `[-l,l)`. -/
def windowDegree (l : ℕ) (p : Fin (2 * l)) : ℤ := (p : ℤ) - l

/-- Shift each chosen, zero-extended echelon column by minus its pivot order on the right. -/
noncomputable def windowLiftBasis (B : Matrix (Fin s × Fin (2 * l)) J D)
    (p : Fin s → Fin (2 * l)) (cols : Fin s → J) : Matrix (Fin s) (Fin s) (Laur D) :=
  Matrix.of fun i j => winLift l (B.col (cols j)) i * piPow (-windowDegree l (p j))

/-- **The lift of the echelon columns** is a strictly normalized basis of the
inverse-image lattice. The selected column for each coordinate is the first pivot there. -/
theorem isStrictBasis_windowLift [DecidableEq J] (B : Matrix (Fin s × Fin (2 * l)) J D)
    (rows : J → Fin s × Fin (2 * l)) (p : Fin s → Fin (2 * l)) (cols : Fin s → J)
    (hId : B.submatrix rows id = 1)
    (hLead : ∀ q j, finProdFinEquiv q < finProdFinEquiv (rows j) → B q j = 0)
    (hStable : ShiftStable l (LinearMap.range (mulVecRight B)))
    (hPick : ∀ i, rows (cols i) = (i, p i))
    (hMin : ∀ i t, t < p i → (i, t) ∉ Set.range rows) :
    IsStrictBasis (winPre l (LinearMap.range (mulVecRight B))) (windowLiftBasis B p cols)
      (fun i => windowDegree l (p i)) := by
  let X := LinearMap.range (mulVecRight B)
  let d := fun i => windowDegree l (p i)
  let y := fun i => winLift l (B.col (cols i))
  have hy (i : Fin s) : y i ∈ winPre l X := by
    have hl := winVec_winLift l (B.col (cols i))
    refine ⟨hl.2, ?_⟩
    change winVec l (y i) ∈ LinearMap.range (mulVecRight B)
    rw [show winVec l (y i) = B.col (cols i) from hl.1, range_mulVecRight_eq_span]
    exact Submodule.subset_span ⟨cols i, rfl⟩
  have hpiv (i : Fin s) : (i, p i) ∈ Set.range rows := ⟨cols i, hPick i⟩
  have hentry (i : Fin s) (q : Fin s × Fin (2 * l)) (hq : q ∈ Set.range rows)
      (hne : q ≠ (i, p i)) : B q (cols i) = 0 := by
    obtain ⟨j, hj⟩ := hq
    have h : j ≠ cols i := by
      intro he
      exact hne (hj.symm.trans (he ▸ hPick i))
    rw [← hj]
    change (B.submatrix rows id) j (cols i) = 0
    rw [hId, Matrix.one_apply_ne h]
  have hy0 (i k : Fin s) (hk : k < i) : y i k = 0 := by
    have he (t : Fin (2 * l)) : B (k, t) (cols i) = 0 := by
      apply hLead
      rw [hPick]
      exact windowIndex_lt.mpr (Or.inl hk)
    simp only [y, winLift, Matrix.col_apply, he, map_zero, zero_mul, Finset.sum_const_zero]
  have hyi (i : Fin s) : y i i = piPow (d i) := by
    have hd : B (i, p i) (cols i) = 1 := by
      rw [← hPick]
      change (B.submatrix rows id) (cols i) (cols i) = 1
      rw [hId, Matrix.one_apply_eq]
    have hz (t : Fin (2 * l)) (ht : t ≠ p i) : B (i, t) (cols i) = 0 := by
      rcases lt_or_gt_of_ne ht with h | h
      · apply hLead
        rw [hPick]
        exact windowIndex_lt.mpr (Or.inr ⟨rfl, h⟩)
      · exact hentry i _ (windowPivot_of_le hId hLead hStable (hpiv i) h.le)
          (fun he => ht (congrArg Prod.snd he))
    change (∑ t : Fin (2 * l), MNSeries.C (B (i, t) (cols i)) * piPow ((t : ℤ) - l)) = _
    rw [Finset.sum_eq_single (p i)]
    · rw [hd, map_one, one_mul]
      rfl
    · intro t _ ht
      rw [hz t ht, map_zero, zero_mul]
    · simp
  have hyhigh (i k : Fin s) (hk : i < k) (a : ℤ) (ha : d k ≤ a) :
      coeffL (y i k) a = 0 := by
    rw [show y i = winLift l (B.col (cols i)) from rfl, coeffL_winLift]
    split_ifs with hw
    · let t : Fin (2 * l) := ⟨(a + l).toNat, by omega⟩
      change B (k, t) (cols i) = 0
      have ht : p k ≤ t := by
        change ((p k : Fin (2 * l)).val : ℤ) - l ≤ a at ha
        change (p k).val ≤ (a + l).toNat
        omega
      exact hentry i _ (windowPivot_of_le hId hLead hStable (hpiv k) ht)
        (fun he => hk.ne (congrArg Prod.fst he).symm)
    · rfl
  have hleast (i : Fin s) (x : Fin s → Laur D) (hx : x ∈ winPre l X)
      (hx0 : ∀ k < i, x k = 0) (hxi : x i ≠ 0) : ordZ (y i i) ≤ ordZ (x i) := by
    rw [hyi, ordZ_piPow]
    by_contra! h
    have hl : -(l : ℤ) ≤ ordZ (x i) := by
      by_contra! hlt
      exact coeffL_ordZ hxi (mem_piLat.mp hx.1 i _ hlt)
    have ht : ordZ (x i) + l < 2 * (l : ℤ) := by
      have hp := (p i).isLt
      change ordZ (x i) < ((p i).val : ℤ) - l at h
      omega
    let t : Fin (2 * l) := ⟨(ordZ (x i) + l).toNat, by omega⟩
    have htd : (t : ℤ) - l = ordZ (x i) := by
      change (((ordZ (x i) + l).toNat : ℕ) : ℤ) - l = _
      omega
    have htp : t < p i := by
      change ordZ (x i) < ((p i).val : ℤ) - l at h
      change (ordZ (x i) + l).toNat < (p i).val
      omega
    apply hMin i t htp
    apply (windowPivot_iff B rows hId hLead (i, t)).mpr
    refine ⟨winVec l x, hx.2, ?_, ?_⟩
    · intro a ha
      rw [winVec_apply]
      rcases windowIndex_lt.mp ha with hlt | ⟨he, hlt⟩
      · rw [hx0 _ hlt, coeffL_zero]
      · change a.1 = i at he
        rw [he]
        apply coeffL_lt_ordZ
        change a.2.val < t.val at hlt
        omega
    · rw [winVec_apply, htd]
      exact coeffL_ordZ hxi
  have he : windowLiftBasis B p cols * diagonal (fun i => piPow (d i)) =
      Matrix.of (fun i j => y j i) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal]
    change y j i * piPow (-d j) * piPow (d j) = y j i
    rw [mul_assoc, piPow_mul, neg_add_cancel, piPow_zero, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change latOf (windowLiftBasis B p cols * diagonal (fun i => piPow (d i))) = winPre l X
    rw [he]
    exact latOf_eq_of_lead (isRClosed_winPre hStable) y hy hy0
      (fun i => by rw [hyi]; exact piPow_ne_zero' _) hleast
  · intro i j hij
    change y j i * piPow (-d j) = 0
    rw [hy0 j i hij, zero_mul]
  · intro i
    change y i i * piPow (-d i) = 1
    rw [hyi, piPow_mul, add_neg_cancel, piPow_zero]
  · intro i j hij t ht
    change coeffL (y j i * piPow (-d j)) t = 0
    rw [coeffL_mul_piPow]
    exact hyhigh j i hij _ (by change d i - d j ≤ t at ht; omega)

end Counting.OptFP

