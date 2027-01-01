module

public import SchubertCounting.Paper.CountingFullDifferentialCornerValues
public import SchubertCounting.Paper.CountingFullDifferentialLeadingPivots
public import SchubertCounting.Paper.CountingFullDifferentialTargetTensor
public import SchubertCounting.Paper.CountingFullDifferentialReversingRows

/-! # The advancing row pivots are the consecutive Monge corner pivots -/

@[expose] public section

namespace Counting

open Matrix FullDifferential

variable {m : ℕ} {k K Γ V : Type*} [CommRing k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module K V] [Module k V]

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

private def reversePrecedingRows (s : ℕ) : Equiv.Perm (Fin (s + 1)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr Fin.revPerm (Equiv.refl (Fin 1))).trans finSumFinEquiv)

private theorem reversePrecedingRows_last {s : ℕ} :
    reversePrecedingRows s (Fin.last s) = Fin.last s := by
  have he : Fin.last s = finSumFinEquiv (Sum.inr (0 : Fin 1)) := rfl
  simp only [he, reversePrecedingRows, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem reversePrecedingRows_castSucc {s : ℕ} (i : Fin s) :
    reversePrecedingRows s i.castSucc = i.rev.castSucc := by
  have hi : i.castSucc = finSumFinEquiv (Sum.inl i : Fin s ⊕ Fin 1) := rfl
  have hr : i.rev.castSucc = finSumFinEquiv (Sum.inl i.rev : Fin s ⊕ Fin 1) := rfl
  simp only [hi, hr, reversePrecedingRows, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem sign_ne_zero {s : ℕ} (θ : Equiv.Perm (Fin s)) : (θ.sign : K) ≠ 0 := by
  rcases Int.units_eq_one_or θ.sign with h | h <;> simp [h]

private theorem sign_logDerivative (D : Derivation k K V) {s : ℕ} (θ : Equiv.Perm (Fin s)) :
    logDerivative D (θ.sign : K) = 0 := by
  rcases Int.units_eq_one_or θ.sign with h | h <;> simp [h]

/-- A row order whose leading square has the consecutive corner rows, with the
advancing row last, reads the specified corner pivot. -/
theorem orderedLogPivots_eq_corner_of_prefix (D : Derivation k K V) (A : U)
    (ν : AddValuation K (WithTop Γ)) (hT : IsMongeTarget ν A.val)
    (e : LowerPos (m + 1)) (ρ : Equiv.Perm (Fin (m + 1)))
    (hlast : ρ (Fin.castLE e.col.isLt (Fin.last e.col.val)) = e.row)
    (hprev : ∀ i : Fin e.col.val,
      ρ (Fin.castLE e.col.isLt i.castSucc) = cornerPivotRow e i.rev.castSucc) :
    orderedLogPivots D A ρ e.row = logDerivative D (cornerPivot A.val e) := by
  let c := e.col.val
  let hs : c + 1 ≤ m + 1 := e.col.isLt
  let hp : c ≤ m + 1 := Nat.le_of_succ_le hs
  let B := (permMatrixUnit K (m + 1) ρ)⁻¹ * A
  let S := cornerPivotSquare A.val e
  let P := cornerPivotPrefix A.val e
  let θ := reversePrecedingRows c
  let θp : Equiv.Perm (Fin c) := Fin.revPerm
  have hRow (i j) : B.val i j = A.val (ρ i) j := by
    change (((permMatrixUnit K (m + 1) ρ)⁻¹).val * A.val) i j = _
    rw [← map_inv]
    change ((permBlock ρ⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) K) * A.val) i j = _
    rw [permBlock_mul_apply]
    rfl
  have hLeadingS : leadingPivotSquare B.val (c + 1) hs = S.submatrix θ id := by
    refine Matrix.ext fun i j => ?_
    have hri (i) : ρ (Fin.castLE hs i) = cornerPivotRow e (θ i) := by
      refine Fin.lastCases ?_ (fun l => ?_) i
      · rw [show θ (Fin.last c) = Fin.last c from reversePrecedingRows_last, cornerPivotRow_last]
        exact hlast
      · rw [show θ l.castSucc = l.rev.castSucc from reversePrecedingRows_castSucc l]
        exact hprev l
    change B.val (Fin.castLE hs i) (Fin.castLE hs j) =
      A.val (cornerPivotRow e (θ i)) (cornerPivotCol e j)
    rw [hRow, hri]
    rfl
  have hLeadingP : leadingPivotSquare B.val c hp = P.submatrix θp id := by
    refine Matrix.ext fun i j => ?_
    have h := hprev i
    rw [Fin.castLE_castSucc] at h
    change B.val (Fin.castLE hp i) (Fin.castLE hp j) =
      A.val (cornerPivotRow e i.rev.castSucc) (cornerPivotCol e j.castSucc)
    rw [hRow, h]
    rfl
  have hv := cornerPivot_value ν hT e
  have hS : S.det ≠ 0 := fun he =>
      hv.1 (by simp [cornerPivot, show (cornerPivotSquare A.val e).det = 0 from he])
  have hP : P.det ≠ 0 := hv.2.1
  have hS' : (leadingPivotSquare B.val (c + 1) hs).det ≠ 0 := by
    rw [hLeadingS, Matrix.det_permute]
    exact mul_ne_zero (sign_ne_zero θ) hS
  have hP' : (leadingPivotSquare B.val c hp).det ≠ 0 := by
    rw [hLeadingP, Matrix.det_permute]
    exact mul_ne_zero (sign_ne_zero θp) hP
  have hSlog : logDerivative D (leadingPivotSquare B.val (c + 1) hs).det =
      logDerivative D S.det := by
    rw [hLeadingS, Matrix.det_permute, logDerivative_mul D (sign_ne_zero θ) hS,
        sign_logDerivative, zero_add]
  have hPlog : logDerivative D (leadingPivotSquare B.val c hp).det = logDerivative D P.det := by
    rw [hLeadingP, Matrix.det_permute, logDerivative_mul D (sign_ne_zero θp) hP,
        sign_logDerivative, zero_add]
  change matrixLogPivots D B (ρ.symm e.row) = logDerivative D (S.det / P.det)
  rw [← hlast, Equiv.symm_apply_apply, matrixLogPivot_eq_leading_ratio D B hs hS' hP',
    div_eq_mul_inv, logDerivative_mul D hS' (inv_ne_zero hP'),
        logDerivative_inv D hP', hSlog, hPlog,
    div_eq_mul_inv, logDerivative_mul D hS (inv_ne_zero hP), logDerivative_inv D hP]

/-- At the step in row `j` with offset `t`, the advancing pivot comes from column
`j - 1 - t` of that row. -/
theorem targetAdvancingLogPivot_eq_corner_at (D : Derivation k K V) (A : U)
    (ν : AddValuation K (WithTop Γ)) (hT : IsMongeTarget ν A.val)
    (j : Fin (m + 1)) (t : Fin j.val)
    (i : Fin (insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))).length)
    (hi : i.val = (insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
        j.val).length + t.val) :
    let c : Fin (m + 1) := ⟨j.val - 1 - t.val, lt_of_le_of_lt (by omega) j.isLt⟩
    let e : LowerPos (m + 1) := LowerPos.mk j c (by change j.val - 1 - t.val ≤ j.val; omega)
    targetAdvancingLogPivot D A i = logDerivative D (cornerPivot A.val e) := by
  intro c e
  let word := insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
  let leftOrder := wordPerm (word.take i.val)
  let nextOrder := wordPerm (word.take (i.val + 1))
  let r := letterRight (n := m + 1) word[i.val]
  have hLetter : (word[i.val]).val = j.val - 1 - t.val := by
    obtain ⟨h, hLetter⟩ := reversalStage_letter j t
    simpa only [hi] using hLetter
  have hr : r.val = j.val - t.val := by
    change (word[i.val]).val + 1 = _
    have ht := t.isLt
    omega
  have hAdv : leftOrder r = j := by
    apply Fin.ext
    change (wordPerm (word.take i.val) r).val = _
    rw [hi, reversalStage_perm_apply j t.val t.isLt.le r hr.le, ite_eq_left hr]
  have hOrder (x : Fin (m + 1)) (hx : x.val ≤ c.val) :
      (nextOrder x).val = if x.val = c.val then j.val else j.val - 1 - x.val := by
    change (wordPerm (word.take (i.val + 1)) x).val = _
    have hc : c.val = j.val - (t.val + 1) := by change j.val - 1 - t.val = _; omega
    rw [hi, Nat.add_assoc, hc]
    exact reversalStage_perm_apply j (t.val + 1) t.isLt x (hc ▸ hx)
  change orderedLogPivots D A nextOrder (leftOrder r) = _
  rw [hAdv]
  refine orderedLogPivots_eq_corner_of_prefix D A ν hT e nextOrder ?_ ?_
  · apply Fin.ext
    exact (hOrder (Fin.castLE e.col.isLt (Fin.last e.col.val)) le_rfl).trans (ite_eq_left rfl)
  · intro l
    apply Fin.ext
    have he := hOrder (Fin.castLE e.col.isLt l.castSucc) l.isLt.le
    change (nextOrder (Fin.castLE e.col.isLt l.castSucc)).val = _
    rw [he]
    change (if l.val = c.val then j.val else j.val - 1 - l.val) = _
    rw [ite_eq_right (show l.val ≠ c.val from l.isLt.ne)]
    change j.val - 1 - l.val = j.val - c.val + l.rev.val
    simp only [Fin.val_rev]
    change j.val - 1 - l.val = j.val - c.val + (c.val - (l.val + 1))
    have hl : l.val < c.val := l.isLt
    have hcl : c.val ≤ j.val := e.col_le_row
    omega

end Counting
