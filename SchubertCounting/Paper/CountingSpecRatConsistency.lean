module

public import SchubertCounting.Paper.CountingSpecGraphbounds
public import SchubertCounting.Paper.CountingRankPuiseuxConsistency
public import SchubertCounting.Paper.CountingFormula

/-! # Consistency over the rationals

Proposition 5.5 with `K = ℚ` and the algebraically closed field `ℂ ⊇ ℚ`, at the field
`𝔽 = IterPuiseux N` of iterated Puiseux series with its valuation `ν_ω`, the valued target
`g_p = s^{ω_p}` and the monomial point `r_i = s^{Val_ω(L)_i}` of `Fib_ω(L)`. Definition 2.38 at
this point is the Cramer-ratio form `IsConsistent` of consistency, so consistency over `ℚ` (the
definition after Proposition 5.5) is consistency.

* `labelConsistentAt_of_isConsistent`: the Cramer-ratio test gives Definition 2.38 at the
  monomial point.
* `isConsistentOver_rat_iff_isConsistent`: consistency over `ℚ` is consistency.
-/

@[expose] public section

namespace Counting.Spec

open MvPolynomial GaussSeries BruhatIntervals.TypeA SeriesFields IterPuiseux

noncomputable section

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- At a valued target `g` over `IterPuiseux N` and a point `q` with `ν(q) = Val_ω(L)`, a label
passing the Cramer-ratio test `IsConsistent` is consistent in the sense of Definition 2.38: the
distinguished ratio of each nonanchor row has value zero and the others positive value. -/
theorem labelConsistentAt_of_isConsistent {ω : LowerPos n → Fin b → ℚ}
    {T : Matrix (Fin n) (Fin n) (IterPuiseux b)} {q : Fin (numParams a a' z) → IterPuiseux b}
    {L : Label n (numParams a a' z)} (hL : L.IsLabel z) (hT : IsValuedTarget ω T)
    (hq : ∀ i, q i ≠ 0) (hω : LinearIndependent ℚ ω) (hW : ∀ i, valVec b (q i) = L.values ω i)
    (hC : IsConsistent a a' z ω L) :
    LabelConsistentAt (k := ℂ) (val b) L hL T q := by
  obtain ⟨hD, h⟩ := hC
  refine ⟨fun h0 => hD ((anchorDetZ_map a a' z L).symm.trans h0), fun i => ?_, fun i j => ?_⟩
  · intro p
    rw [val_labelCramerRatio_eq_hatVal hL hT hq hω hW hD]
    exact (h _ _).1 (anchorRows_labelCol hL _)
  · intro p hj
    rw [val_labelCramerRatio_eq_hatVal hL hT hq hω hW hD]
    exact (h _ _).2 fun h' => hj (anchorRows_injective hL.card_anchor
      (h'.trans (anchorRows_labelCol hL _).symm))

variable (u v w : Equiv.Perm (Fin n))

local notation "a₁" => Fin.revPerm * u
local notation "a₂" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w

/-- **Consistency over `ℚ` is consistency.** For a basis `ω` and a label `L`, `L` is consistent
over `ℚ` (`det Inc_𝒜(q) ≠ 0` over `ℚ` and (5.6)) if and only if it passes the Cramer-ratio test.
By Proposition 5.5 with `K = ℚ ⊆ ℂ`, both are Definition 2.38 over `ℂ` at the valued target
`g_p = s^{ω_p}` over `IterPuiseux N` and the monomial point `r_i = s^{Val_ω(L)_i}`. -/
theorem isConsistentOver_rat_iff_isConsistent (ω : LowerPos n → Fin b → ℚ)
    (hω : LinearIndependent ℚ ω) (L : Label n (numParams a₁ a₂ ζ)) (hL : L.IsLabel ζ) :
    IsConsistentOver u v w ℚ ω L ↔ IsConsistent a₁ a₂ ζ ω L := by
  let T := valuedTarget (n := n) ω
  have hT : IsValuedTarget ω T := isValuedTarget_valuedTarget ω
  let r (i : Fin (numParams a₁ a₂ ζ)) : IterPuiseux b := monomial b (L.values ω i)
  have hr (i : Fin (numParams a₁ a₂ ζ)) : r i ≠ 0 := monomial_ne_zero b _
  have hW (i : Fin (numParams a₁ a₂ ζ)) : valVec b (r i) = L.values ω i := valVec_monomial b _
  have hTω (e : LowerPos n) : val b (T e.row e.col) = ↑(toLex (ω e)) := by
    rw [val_of_ne_zero b (hT.2 e).1, (hT.2 e).2]
  have hGVal (e : LowerPos n) : val0 (val b) (T e.row e.col) = toLex (ω e) := by
    rw [val0, hTω]
    rfl
  have hQVal (i : Fin (numParams a₁ a₂ ζ)) : val0 (val b) (r i) = toLex (L.values ω i) := by
    rw [val0, val_of_ne_zero b (hr i), hW i]
    rfl
  let E := toLexLinearEquiv ℚ (Fin b → ℚ)
  have hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 (val b) (T e.row e.col))
      (fun i => val0 (val b) (r i)) := by
    intro e
    simp only [hGVal, hQVal]
    have h : ω e - ω (L.anchor e) = ∑ i, L.row e i • L.values ω i := by
      by_cases he : L.anchor e = e
      · simp [he, hL.row_anchor e he]
      · simpa only [rowVal, Int.cast_smul_eq_zsmul] using (L.rowVal_values hL ω he).symm
    replace h := congrArg E h
    simpa only [E, map_sub, map_sum, map_zsmul, coe_toLexLinearEquiv] using h
  have hConst (c : ℂ) (hc : c ≠ 0) : val b (algebraMap ℂ (IterPuiseux b) c) = 0 := by
    rw [val_of_ne_zero b ((map_ne_zero _).mpr hc), valVec_algebraMap b hc]
    rfl
  refine (isConsistentOver_iff_anchorValuation ℚ u v w ω L).trans ((graphbounds (k := ℂ) u v w ℚ
    (val b) L hL ω hω T (fun e => (hT.2 e).1) hTω r hr hConst hCarry).symm.trans ?_)
  exact ⟨isConsistent_of_puiseux_consistentAt hL hT hr hω hW,
    labelConsistentAt_of_isConsistent hL hT hr hω hW⟩

end

end Counting.Spec
