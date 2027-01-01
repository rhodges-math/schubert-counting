module

public import SchubertCounting.Paper.CountingValueLatticeAnchorExpansion
public import SchubertCounting.Paper.CountingResidueAnchorMinimum
public import SchubertCounting.Paper.CountingResidueLabelCount
public import SchubertCounting.Paper.CountingResidueRecoverUnique

/-! # Test consistency by the values of one anchored incidence output -/

@[expose] public section

namespace Counting

open Matrix MvPolynomial

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}
  {k K : Type} {Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

local notation "σ" => Fin (numParams a a' z)

/-- At the label's parameter values and independent prescribed anchor values,
the incidence graph produces the complete target value row exactly when the
label has the valued Cramer consistency property. -/
theorem labelConsistentAt_iff_anchorGraph_value
    (ν : AddValuation K (WithTop Γ)) (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (T : Matrix (Fin n) (Fin n) K) (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (t : AllowedPos z → K) (ht : ∀ j, t j ≠ 0)
    (htVal : ∀ j, ν (t j) = ν (T (anchorRows z L j).row (anchorRows z L j).col))
    (hFull : IsUnit ((paramMatrix a a' z q).submatrix (anchorRows z L) id).det) :
    let G := paramMatrix a a' z q * ((paramMatrix a a' z q).submatrix (anchorRows z L) id)⁻¹
    LabelConsistentAt (k := k) ν L hL T q ↔
      ∀ e : LowerPos n, ν ((G *ᵥ t) e) = ν (T e.row e.col) := by
  classical
  intro G
  let J := anchorRows z L
  let B := (paramMatrix a a' z q).submatrix J id
  let g (e : LowerPos n) := T e.row e.col
  let W (i : σ) := val0 ν (q i)
  let ω (e : LowerPos n) := val0 ν (g e)
  have hAnchor (j : AllowedPos z) : val0 ν (t j) = ω (J j) := by
    apply WithTop.coe_inj.mp
    rw [coe_val0 ν (ht j), coe_val0 ν (hTn (J j)), htVal]
  have hCarry' (e) : ω e - ω (L.anchor e) = ∑ j, L.row e j • W j := hCarry e
  have hInd : LinearIndependent ℚ (Sum.elim (fun j => val0 ν (t j)) W) := by
    rw [funext hAnchor]
    exact Label.anchorParamValues_independent hL ω W hω hCarry'
  have hCoeff (e : LowerPos n) (j : AllowedPos z) :
      G e j = aeval q (cramerNumOver a a' z k L e j) / aeval q (anchorDetOver a a' z k L) :=
    anchor_incidence_coordinate_eq_cramer (k := k) L q e j
  have hCoeffField (e : LowerPos n) (j : AllowedPos z) :
      G e j ∈ IntermediateField.adjoin k (Set.range q) := by
    rw [hCoeff]
    exact (IntermediateField.mem_adjoin_range_iff k q _).2
      ⟨cramerNumOver a a' z k L e j, anchorDetOver a a' z k L, rfl⟩
  have hRatio (e : LowerPos n) (j : AllowedPos z) :
      ν ((G e j * t j) / g e) = ν (labelCramerRatio k L T q e j) := by
    rw [labelCramerRatio, ← hCoeff, ν.map_div, ν.map_mul, htVal, ν.map_mul, ν.map_div]
    change ν (G e j) + ν (g (J j)) - ν (g e) = (ν (g (J j)) - ν (g e)) + ν (G e j)
    rw [sub_eq_add_neg, sub_eq_add_neg]
    ac_rfl
  have hD : anchorDetOver a a' z k L ≠ 0 := by
    intro he
    apply hFull.ne_zero
    rw [← aeval_anchorDetOver (k := k) L q, he, map_zero]
  constructor

  · intro h e
    by_cases he : L.anchor e = e
    · obtain ⟨f, hf⟩ := exists_anchorRows hL.card_anchor he
      change J f = e at hf
      have hRow (j : AllowedPos z) :
          G (J f) j = (1 : Matrix (AllowedPos z) (AllowedPos z) K) f j := by
        change (B * B⁻¹) f j = _
        rw [Matrix.mul_nonsing_inv B hFull]
      rw [← hf]
      have hOut : (G *ᵥ t) (J f) = t f := by
        simp only [Matrix.mulVec, dotProduct, hRow, Matrix.one_apply, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hOut, htVal]
    · obtain ⟨i, hi⟩ := L.exists_nonAnchorAt hL.card_nonAnchor he
      let j₀ := labelCol hL e
      let r (j : AllowedPos z) := (G e j * t j) / g e
      have hZero : ν (r j₀) = 0 := by
        change ν ((G e j₀ * t j₀) / g e) = 0
        rw [hRatio]
        change ν (labelCramerRatio k L T q e (labelCol hL e)) = 0
        rw [← hi]
        exact h.ratio_anchor i
      have hPos (j) (hj : j ≠ j₀) : 0 < ν (r j) := by
        change 0 < ν ((G e j * t j) / g e)
        rw [hRatio, ← hi]
        exact h.ratio_other i j (hi.symm ▸ hj)
      have hLt : ν (r j₀) < ν (∑ j ∈ Finset.univ.erase j₀, r j) :=
        AddValuation.map_lt_sum ν (hZero.trans_ne WithTop.zero_ne_top)
          (fun j hj => hZero.symm ▸ hPos j (Finset.mem_erase.mp hj).1)
      have hSum : ν (∑ j, r j) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          AddValuation.map_add_eq_of_lt_left ν hLt, hZero]
      have hQuot : ν ((G *ᵥ t) e / g e) = 0 := by
        change ν (∑ j, G e j * t j / g e) = 0 at hSum
        rw [Matrix.mulVec, dotProduct, Finset.sum_div]
        exact hSum
      have hU : ν.toValuation ((G *ᵥ t) e) / ν.toValuation (g e) = 1 := by
        rw [← ν.toValuation.map_div]
        exact hQuot
      exact (div_eq_one_iff_eq (ν.toValuation.pos_iff.mpr (hTn e)).ne').mp hU
  · intro h
    have hNorm (i : σ) :
        let e := L.nonAnchorAt hL.card_nonAnchor i
        let j₀ := labelCol hL e
        ν (labelCramerRatio k L T q e j₀) = 0 ∧
          ∀ j, j ≠ j₀ → 0 < ν (labelCramerRatio k L T q e j) := by
      intro e j₀
      let y := (G *ᵥ t) e
      have hy0 : y ≠ 0 := ν.ne_top_iff.mp ((h e).trans_ne (ν.ne_top_iff.mpr (hTn e)))
      have hv : val0 ν y = ω e := by
        apply WithTop.coe_inj.mp
        rw [coe_val0 ν hy0, coe_val0 ν (hTn e)]
        exact h e
      have hCoset : val0 ν y - val0 ν (t j₀) ∈ Submodule.span ℚ (Set.range W) := by
        rw [hv, hAnchor, show J j₀ = L.anchor e from anchorRows_labelCol hL e, hCarry' e]
        apply Submodule.sum_mem
        intro j _
        simpa only [Int.cast_smul_eq_zsmul] using
          (Submodule.span ℚ (Set.range W)).smul_mem (L.row e j : ℚ)
            (Submodule.subset_span (Set.mem_range_self j))
      obtain ⟨hu, hp⟩ := normalized_anchor_sum_values ν q t hq ht hConst hInd hy0 j₀
        hCoset (G e) (hCoeffField e) rfl
      have hvNorm (j) : ν (G e j * t j / y) = ν (labelCramerRatio k L T q e j) := by
        rw [← hRatio, ν.map_div, ν.map_div, show ν y = ν (g e) from h e]
      exact ⟨(hvNorm j₀).symm.trans hu, fun j hj => (hvNorm j) ▸ hp j hj⟩
    exact ⟨hD, fun i => (hNorm i).1, fun i => (hNorm i).2⟩

end Counting
