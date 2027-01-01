module

public import SchubertCounting.Paper.CountingDetOrder
public import SchubertCounting.Paper.CountingRankDigitBorder
public import Mathlib.Logic.Equiv.Option

/-! # Exchanging a row of a maximal minor

Right normalization of an invertible minor produces the identity on its rows. Replacing
one row changes its determinant order by the order of the corresponding normalized
entry, allowing infinite order for a zero entry.
-/

@[expose] public section

namespace Counting.OrderPrice

open Matrix SkewFields CostChange

variable {D n r : Type*} [DivisionRing D] [Fintype n] [DecidableEq n]

/-- Multiplication by a full square adds its order, also for a singular first factor. -/
theorem detOrder_mul_right_unit {A B : Matrix n n (Laur D)} (hB : IsUnit B) :
    detOrder (A * B) = detOrder A + detOrder B := by
  by_cases hA : IsUnit A
  · exact detOrder_mul hA hB
  · have hAB : ¬ IsUnit (A * B) := by
      obtain ⟨u, rfl⟩ := hB
      intro h
      apply hA
      simpa [Matrix.mul_assoc] using h.mul (u⁻¹).isUnit
    rw [detOrder_eq_top_iff.mpr hAB, detOrder_eq_top_iff.mpr hA, top_add]

/-- The coordinates other than `j`, with `j) placed last. -/
private def splitRow (j : n) : {i : n // i ≠ j} ⊕ Fin 1 ≃ n :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique (Fin 1) PUnit)).trans
    (Equiv.subtypeNeSumPUnit.{0} j)

omit [Fintype n] in
@[simp]
private theorem splitRow_inl (j : n) (i : {i : n // i ≠ j}) :
    splitRow j (.inl i) = i := rfl

omit [Fintype n] in
@[simp]
private theorem splitRow_inr (j : n) (i : Fin 1) :
    splitRow j (.inr i) = j := rfl

/-- The order of the identity with its `j`th row replaced is the order of the diagonal entry. -/
theorem detOrder_updateOne (j : n) (u : n → Laur D) :
    detOrder ((1 : Matrix n n (Laur D)).updateRow j u) = ordL (u j) := by
  by_cases hu : u j = 0
  · have hs : ¬ IsUnit ((1 : Matrix n n (Laur D)).updateRow j u) := by
      intro h
      have hker : ((1 : Matrix n n (Laur D)).updateRow j u) *ᵥ Pi.single j 1 = 0 := by
        funext i
        by_cases hi : i = j
        · simp [Matrix.mulVec_single, updateRow_apply, hi, hu]
        · simp [Matrix.mulVec_single, updateRow_apply, hi]
      have hv := congrFun ((isUnit_iff_mulVec_eq_zero _).1 h _ hker) j
      simp at hv
    rw [detOrder_eq_top_iff.mpr hs, hu]
    simp [ordL]
  · let V : Matrix (Fin 1) {i : n // i ≠ j} (Laur D) := fun _ i => u i
    have heq :
        (((1 : Matrix n n (Laur D)).updateRow j u).submatrix (splitRow j) (splitRow j)) =
          fromBlocks 1 0 V (scalarMat (u j)) := by
      refine Matrix.ext fun i k => ?_
      rcases i with i | i <;> rcases k with k | k
      · simp [updateRow_apply, Matrix.one_apply, i.property, Subtype.val_inj]
      · simp [updateRow_apply, i.property]
      · change (1 : Matrix n n (Laur D)).updateRow j u j k.val = u k.val
        simp [updateRow_apply]
      · simp [updateRow_apply, scalarMat]
    have hb : IsOrdDet (fromBlocks 1 0 V (scalarMat (u j))) (ordZ (u j)) := by
      have h := (isOrdDet_lower V).mul
        (CostChange.IsOrdDet.fromBlocks_diag
          ((isIntUnit_one (D := D) (n := {i : n // i ≠ j})).isOrdDet)
          (isOrdDet_scalarMat hu))
      simpa [fromBlocks_multiply] using h
    rw [← heq] at hb
    have h := hb.submatrix (splitRow j).symm
    have hrr : ((((1 : Matrix n n (Laur D)).updateRow j u).submatrix (splitRow j)
        (splitRow j)).submatrix (splitRow j).symm (splitRow j).symm) =
          (1 : Matrix n n (Laur D)).updateRow j u := by
      exact Matrix.ext fun i k => by simp
    rw [hrr] at h
    rw [detOrder_eq_finite h, ordL_of_ne hu]

/-- Exchanging one row changes the order by the selected normalized entry. -/
theorem detOrder_exchange (A : Matrix r n (Laur D)) (I : n → r)
    (S : Matrix n n (Laur D))
    (h₁ : A.submatrix I id * S = 1) (h₂ : S * A.submatrix I id = 1) (j : n) (e : r) :
    detOrder (A.submatrix (Function.update I j e) id) =
      ordL ((A * S) e j) + detOrder (A.submatrix I id) := by
  have heq : A.submatrix (Function.update I j e) id * S =
      (1 : Matrix n n (Laur D)).updateRow j (fun k => (A * S) e k) := by
    refine Matrix.ext fun i k => ?_
    by_cases hi : i = j
    · subst i
      simp [updateRow_apply, Matrix.mul_apply]
    · have h := congrArg (fun B : Matrix n n (Laur D) => B i k) h₁
      simpa [updateRow_apply, Matrix.mul_apply, Function.update_of_ne hi, hi] using h
  have hU : IsUnit (A.submatrix I id) :=
    ⟨⟨A.submatrix I id, S, h₁, h₂⟩, rfl⟩
  have heq' :
      A.submatrix (Function.update I j e) id =
        (1 : Matrix n n (Laur D)).updateRow j (fun k => (A * S) e k) * A.submatrix I id := by
    rw [← heq, Matrix.mul_assoc, h₂, Matrix.mul_one]
  rw [heq', detOrder_mul_right_unit hU, detOrder_updateOne]

/-- If no single-row replacement lowers the order, the normalized graph is integral. -/
theorem integral_graph_of_exchange (A : Matrix r n (Laur D)) (I : n → r)
    (S : Matrix n n (Laur D)) {a : ℤ}
    (h₁ : A.submatrix I id * S = 1) (h₂ : S * A.submatrix I id = 1)
    (hI : IsOrdDet (A.submatrix I id) a)
    (hge : ∀ e j, (a : WithTop ℤ) ≤ detOrder (A.submatrix (Function.update I j e) id)) :
    IsIntMat (A * S) := by
  intro e j
  by_cases hx : (A * S) e j = 0
  · rw [hx]; exact isIntL_zero
  · have h := hge e j
    rw [detOrder_exchange A I S h₁ h₂, detOrder_eq_finite hI, ordL_of_ne hx] at h
    exact (isIntL_iff_ordZ hx).2 (by
      have ha : a ≤ ordZ ((A * S) e j) + a := by exact_mod_cast h
      omega)

end Counting.OrderPrice
