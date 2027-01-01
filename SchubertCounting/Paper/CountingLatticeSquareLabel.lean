module

public import SchubertCounting.Paper.CountingLatticeSquareChart
public import SchubertCounting.Paper.CountingAdmissible

/-!
# The square system of a label: `Δ = det M_J` and the square response

For a label `L` with anchors `J` (matched with the allowed positions in order, `anchorRows`), the
square system at the parameters `q = (x, y)`:
* `allowedEquiv`: the initial coordinates `(j, i)`, `i ∈ I_j`, are the allowed positions `(i, j)`
  of `𝒮`; there are `m` of them.
* `labelSq L q`: **`H`**, with `X = X(x)` applied to the final versions and the anchor rows in the
  order of `J`; `labelObs q`: **`E`**, all lower positions in their order.
* `det_labelSq`: **`Δ = det H = det M_J(q)`**.
* `labelResponse`: **the square response** `G = M M_J⁻¹ = E H⁻¹ I_J` (columns: the allowed
  positions matched with the anchors), whenever `Δ` is a unit.
-/

@[expose] public section

namespace Counting

open Matrix Finset

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- The initial coordinates of the column system are the allowed positions of `𝒮`. -/
def allowedEquiv : (chartCols a' z).InitIdx ≃ AllowedPos z where
  toFun w := ⟨⟨(w.1.2, w.1.1), (mem_filter.1 w.2).2.1⟩, (mem_filter.1 w.2).2.2⟩
  invFun f := ⟨(f.1.col, f.1.row), mem_filter.2 ⟨mem_univ _, f.1.col_le_row, f.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {R : Type*} [CommRing R] (L : Label n (numParams a a' z))
  (q : Fin (numParams a a' z) → R)

/-- **The square `H` of the square system** for the label `L` at the parameters `q`. -/
noncomputable def labelSq : Matrix ((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx)
    ((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx) R :=
  (chartCols a' z).sq (shearX a z (xPart (paramCount a z) q)) (chartY a a' z q)
    (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
    (fun w => (anchorRows z L (allowedEquiv a' z w)).col)

/-- **The observation matrix `E` of the square system**: the lower entries of `X` times the final
versions, in row order. -/
def labelObs : Matrix (LowerPos n) ((chartCols a' z).InitIdx ⊕ (chartCols a' z).NewIdx) R :=
  (chartCols a' z).obs (shearX a z (xPart (paramCount a z) q)) LowerPos.row LowerPos.col

/-- `M_J(q)`: the anchor rows of `M(q)`. -/
noncomputable def anchorMatAt : Matrix (AllowedPos z) (AllowedPos z) R :=
  (paramMatrix a a' z q).submatrix (anchorRows z L) id

/-- The anchor square of the column system is `M_J(q)` in the initial coordinates. -/
theorem anchorSq_label :
    (chartCols a' z).anchorSq (shearX a z (xPart (paramCount a z) q)) (chartY a a' z q)
      (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
      (fun w => (anchorRows z L (allowedEquiv a' z w)).col) =
    (anchorMatAt a a' z L q).submatrix (allowedEquiv a' z) (allowedEquiv a' z) := by
  ext w w'
  rw [ColSystem.anchorSq_apply, prodSteps_chart]
  rfl

/-- The observations of the column system are `M(q)` in the initial coordinates. -/
theorem obsFull_label :
    (chartCols a' z).obsFull (shearX a z (xPart (paramCount a z) q)) (chartY a a' z q)
      LowerPos.row LowerPos.col = (paramMatrix a a' z q).submatrix id (allowedEquiv a' z) := by
  ext e w'
  rw [ColSystem.obsFull_apply, prodSteps_chart]
  rfl

/-- **`Δ = det H = det M_J(q)`.** -/
theorem det_labelSq : (labelSq a a' z L q).det = (anchorMatAt a a' z L q).det := by
  rw [labelSq, ColSystem.det_sq, anchorSq_label, det_submatrix_equiv_self]

/-- **The square response** `G = M M_J⁻¹ = E H⁻¹ I_J` (the column of the initial coordinate `w`
belongs to the anchor matched with the allowed position of `w`), whenever `Δ` is a unit. -/
theorem labelResponse (hdet : IsUnit (anchorMatAt a a' z L q).det) :
    labelObs a a' z q * (labelSq a a' z L q)⁻¹ * (chartCols a' z).inclJ =
      (paramMatrix a a' z q * (anchorMatAt a a' z L q)⁻¹).submatrix id (allowedEquiv a' z) := by
  have hd : IsUnit ((chartCols a' z).anchorSq (shearX a z (xPart (paramCount a z) q))
      (chartY a a' z q) (fun w => (anchorRows z L (allowedEquiv a' z w)).row)
      (fun w => (anchorRows z L (allowedEquiv a' z w)).col)).det := by
    rw [anchorSq_label, det_submatrix_equiv_self]; exact hdet
  rw [labelObs, labelSq, ColSystem.obs_mul_inv_mul_incl _ _ _ _ _ _ _ hd, obsFull_label,
    anchorSq_label, inv_submatrix_equiv, submatrix_mul_equiv]

/-- Every list of recorded steps is at most as long as the number of omissions. -/
theorem length_invSteps_le (σ : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) : (invSteps σ word choices).length ≤ choices.count false := by
  induction word generalizing σ choices with
  | nil => simp [invSteps]
  | cons i word ih =>
    cases choices with
    | nil => simp [invSteps]
    | cons b choices =>
      cases b with
      | true => simpa [invSteps] using ih _ choices
      | false => simpa [invSteps] using ih σ choices

end Counting
