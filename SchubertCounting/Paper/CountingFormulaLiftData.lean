module

public import SchubertCounting.Paper.CountingFormulaReduce

/-!
# The reduced equations of a consistent label (proof of Theorem 1.5)

For a consistent label with values `W` (linearly independent over `ℚ`) the shifts `κ_{ef}`
of the normalized equations vanish at the anchor of `e` and are positive elsewhere, and the
exponent of the lowest term of `G_{e j(e)}` is the row `α_e` (`lowExp_sub_eq_row`). Hence at the
nonanchor positions `e_1, …, e_d` the reduced equations are `A_k r^β = B_k r^{γ_k}` with
nonzero constants and `γ_k - β = α_{e_k}`, the rows of `𝓔` (`torusExp_eq_exponentMatrix`).
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {ω : LowerPos n → Fin b → ℚ}
  {L : Label n (numParams a a' z)} (hL : L.IsLabel z) (hA : IsConsistent a a' z ω L)

/-- The column of the anchor of `e`. -/
noncomputable def labelCol (e : LowerPos n) : AllowedPos z :=
  Classical.choose (exists_anchorRows hL.card_anchor (hL.anchor_anchor e))

/-- The column of the anchor of `e` is matched with the anchor of `e`. -/
theorem anchorRows_labelCol (e : LowerPos n) : anchorRows z L (labelCol hL e) = L.anchor e :=
  Classical.choose_spec (exists_anchorRows hL.card_anchor (hL.anchor_anchor e))

include hL hA

/-- `G_{e j(e)} ≠ 0` for a consistent label. -/
theorem cramerNum_labelCol_ne (e : LowerPos n) : cramerNum a a' z L e (labelCol hL e) ≠ 0 := by
  intro h
  have := (hA.2 e (labelCol hL e)).1 (anchorRows_labelCol hL e)
  simp only [hatVal, h, ↓reduceIte] at this
  exact WithTop.top_ne_zero this

/-- `κ_{e j(e)} = 0` for a consistent label. -/
theorem labelShift_labelCol (e : LowerPos n) :
    labelShift ω L (L.values ω) e (labelCol hL e) = 0 := by
  have h := (hA.2 e (labelCol hL e)).1 (anchorRows_labelCol hL e)
  simp only [hatVal, cramerNum_labelCol_ne hL hA e, ↓reduceIte, monoVal_eq hL] at h
  have h' : polyVec (L.values ω) (cramerNum a a' z L e (labelCol hL e)) -
      polyVec (L.values ω) (anchorDet a a' z L) + ω (anchorRows z L (labelCol hL e)) - ω e = 0 :=
    toLex.injective (WithTop.coe_eq_zero.1 h)
  rw [labelShift, show ∀ A B C D : Fin b → ℚ, A + B - C - D = A - C + B - D by intros; abel]
  exact h'

/-- `κ_{ef} > 0` at the other columns with `D_{ef} ≠ 0`, for a consistent label. -/
theorem labelShift_pos (e : LowerPos n) (f : AllowedPos z) (hf : f ≠ labelCol hL e)
    (hN : cramerNum a a' z L e f ≠ 0) :
    toLex (0 : Fin b → ℚ) < toLex (labelShift ω L (L.values ω) e f) := by
  have hne : anchorRows z L f ≠ L.anchor e := fun h => hf
    (anchorRows_injective hL.card_anchor (h.trans (anchorRows_labelCol hL e).symm))
  have h := (hA.2 e f).2 hne
  simp only [hatVal, hN, ↓reduceIte, monoVal_eq hL] at h
  have h' := WithTop.coe_lt_coe.1 (withTop_zero_eq ▸ h)
  rw [labelShift, show ∀ A B C D : Fin b → ℚ, A + B - C - D = A - C + B - D by intros; abel]
  exact h'

/-- `κ_{ef} ≥ 0` wherever `D_{ef} ≠ 0`, for a consistent label. -/
theorem labelShift_nonneg (e : LowerPos n) (f : AllowedPos z)
    (hN : cramerNum a a' z L e f ≠ 0) :
    toLex (0 : Fin b → ℚ) ≤ toLex (labelShift ω L (L.values ω) e f) := by
  by_cases hf : f = labelCol hL e
  · rw [hf, labelShift_labelCol hL hA]
  · exact (labelShift_pos hL hA e f hf hN).le

/-- **The exponent of the lowest term of `G_{e j(e)}` is `α_e`.** -/
theorem lowExp_sub_eq_row (hω : LinearIndependent ℚ ω) (e : LowerPos n) :
    (fun i => (lowExp (L.values ω) (cramerNum a a' z L e (labelCol hL e)) i : ℤ) -
      (lowExp (L.values ω) (anchorDet a a' z L) i : ℤ)) = L.row e := by
  refine rowVal_injective (Label.linearIndependent_values hL hω) ?_
  have h1 : (fun i => (lowExp (L.values ω) (cramerNum a a' z L e (labelCol hL e)) i : ℤ) -
      (lowExp (L.values ω) (anchorDet a a' z L) i : ℤ)) =
      (fun i => (lowExp (L.values ω) (cramerNum a a' z L e (labelCol hL e)) i : ℤ)) -
        fun i => (lowExp (L.values ω) (anchorDet a a' z L) i : ℤ) := rfl
  rw [h1, rowVal_sub, ← expVal_eq_rowVal, ← expVal_eq_rowVal,
    expVal_lowExp _ (cramerNum_labelCol_ne hL hA e), expVal_lowExp _ hA.1]
  have h2 := labelShift_labelCol hL hA e
  rw [labelShift, anchorRows_labelCol hL e] at h2
  by_cases he : L.anchor e = e
  · rw [hL.row_anchor e he]
    simp only [rowVal, Pi.zero_apply, Int.cast_zero, zero_smul, Finset.sum_const_zero]
    rw [he] at h2
    rw [← h2]
    abel
  · rw [Label.rowVal_values hL ω he, ← sub_eq_zero, ← h2]
    abel

end Counting
