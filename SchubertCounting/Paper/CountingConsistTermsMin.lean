module

public import SchubertCounting.Paper.CountingConsistTerms
public import SchubertCounting.Paper.CountingResidueIndependentCount

/-! # The minimizing anchor and the lowest term (Lemma 2.42)

The setting of `CountingConsistDef`. For a consistent label and `q ∈ Par_ω(L)`, the minimum in
(2.43) is attained only at `a = a(p)` (`graphbounds_unique_min`), and for a nonanchor position `p`
the lowest term of `Inc^(q)_{p,a(p)}` is `c q^{𝓔_p}` with `c ∈ 𝕜^×`
(`graphbounds_lowest_term`). Both are read off the Cramer form `LabelConsistentAt` of
consistency at `q`, which `labelConsistentAt_of_graphbounds` provides.

* `consistent_terms`: **Lemma 2.42**.
* `isConsistentLabel_iff_labelConsistentAt`, `consistentLabelsWrt_eq_valuation`:
  Definition 2.38 agrees with the Cramer form `LabelConsistentAt` and `Lab_ω(w)` with
  `valuationConsistentLabels`.
-/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial Matrix

variable {n : ℕ} {k K : Type} {Γ : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]
variable {a a' z : Equiv.Perm (Fin n)}

local notation "σ" => Fin (numParams a a' z)

variable (ν : AddValuation K (WithTop Γ)) {L : Label n (numParams a a' z)}
  (T : Matrix (Fin n) (Fin n) K)

omit [Module ℚ Γ] in
/-- The minimum in (2.43) is attained at `a(p)`, and only there. -/
theorem graphbounds_unique_min (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0) (q : σ → K)
    (hU : IsUnit ((paramMatrix a a' z q).submatrix (anchorRows z L) id).det)
    (hc : LabelConsistentAt (k := k) ν L hL T q) (p : LowerPos n) :
    ν (hatIncAt a a' z L q p (labelCol hL p)) +
        ν (T (anchorRows z L (labelCol hL p)).row (anchorRows z L (labelCol hL p)).col) =
      ν (T p.row p.col) ∧
    ∀ j, j ≠ labelCol hL p → ν (T p.row p.col) <
      ν (hatIncAt a a' z L q p j) + ν (T (anchorRows z L j).row (anchorRows z L j).col) := by
  classical
  let J := anchorRows z L
  let G := hatIncAt a a' z L q
  have hgp : ν (T p.row p.col) ≠ ⊤ := ν.ne_top_iff.mpr (hTn p)
  by_cases he : L.anchor p = p
  · have hf : J (labelCol hL p) = p := (anchorRows_labelCol hL p).trans he
    have hRow (j : AllowedPos z) :
        G (J (labelCol hL p)) j =
          (1 : Matrix (AllowedPos z) (AllowedPos z) K) (labelCol hL p) j := by
      change (((paramMatrix a a' z q).submatrix J id) *
        ((paramMatrix a a' z q).submatrix J id)⁻¹) (labelCol hL p) j = _
      rw [Matrix.mul_nonsing_inv _ hU]
    rw [hf] at hRow
    refine ⟨?_, fun j hj => ?_⟩
    · change ν (G p (labelCol hL p)) + ν (T (J (labelCol hL p)).row (J (labelCol hL p)).col) = _
      rw [hRow, Matrix.one_apply_eq, ν.map_one, zero_add, hf]
    · change _ < ν (G p j) + _
      rw [hRow, Matrix.one_apply_ne (Ne.symm hj), ν.map_zero, top_add]
      exact lt_top_iff_ne_top.mpr hgp
  · obtain ⟨i, hi⟩ := L.exists_nonAnchorAt hL.card_nonAnchor he
    have hRatio (j : AllowedPos z) : ν ((G p j * T (J j).row (J j).col) / T p.row p.col) =
        ν (labelCramerRatio k L T q p j) := by
      rw [labelCramerRatio, ← hatIncAt_eq_cramer (k := k), ν.map_div, ν.map_mul, ν.map_mul,
        ν.map_div]
      change ν (G p j) + ν (T (J j).row (J j).col) - ν (T p.row p.col) =
        (ν (T (J j).row (J j).col) - ν (T p.row p.col)) + ν (G p j)
      rw [sub_eq_add_neg, sub_eq_add_neg]
      ac_rfl
    have hval (j : AllowedPos z) : ν (G p j) + ν (T (J j).row (J j).col) =
        ν ((G p j * T (J j).row (J j).col) / T p.row p.col) + ν (T p.row p.col) := by
      rw [← ν.map_mul, ← ν.map_mul, div_mul_cancel₀ _ (hTn p)]
    have h0 : ν (labelCramerRatio k L T q p (labelCol hL p)) = 0 := by
      rw [← hi]
      exact hc.ratio_anchor i
    have hpos (j : AllowedPos z) (hj : j ≠ labelCol hL p) :
        0 < ν (labelCramerRatio k L T q p j) := by
      rw [← hi] at hj ⊢
      exact hc.ratio_other i j hj
    refine ⟨?_, fun j hj => ?_⟩
    · change ν (G p (labelCol hL p)) + ν (T (J (labelCol hL p)).row (J (labelCol hL p)).col) = _
      rw [hval, hRatio, h0, zero_add]
    · change _ < ν (G p j) + ν (T (J j).row (J j).col)
      rw [hval, hRatio]
      calc ν (T p.row p.col) = 0 + ν (T p.row p.col) := (zero_add _).symm
        _ < _ := WithTop.add_lt_add_right hgp (hpos j hj)

/-- For each nonanchor position `p`, the lowest term of `Inc^(q)_{p,a(p)}` is `c q^{𝓔_p}` with
`c ∈ 𝕜^×` (`HasLabelLowestTerm`). -/
theorem graphbounds_lowest_term (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i)))
    (hc : LabelConsistentAt (k := k) ν L hL T q) (i : σ) :
    HasLabelLowestTerm (k := k) ν L hL q i := by
  classical
  have hW : LinearIndependent ℚ (fun i => val0 ν (q i)) :=
    (anchorParam_values_independent ν T hL hω q hCarry
      (fun j => T (anchorRows z L j).row (anchorRows z L j).col) fun _ => rfl).comp
      Sum.inr Sum.inr_injective
  let D := anchorDetOver a a' z k L
  let N (i : σ) := cramerNumOver a a' z k L (L.nonAnchorAt hL.card_nonAnchor i)
    (labelCol hL (L.nonAnchorAt hL.card_nonAnchor i))
  have hD : D ≠ 0 := hc.anchorDet_ne
  have hN (i : σ) : N i ≠ 0 := by
    intro h0
    have h1 := hc.ratio_anchor i
    simp only [labelCramerRatio] at h1
    change ν (_ * (aeval q (N i) / _)) = 0 at h1
    rw [h0, map_zero, zero_div, mul_zero, ν.map_zero] at h1
    exact WithTop.top_ne_zero h1
  have hex (i : σ) : ∃ dm : (σ →₀ ℕ) × (σ →₀ ℕ), dm.1 ∈ D.support ∧ dm.2 ∈ (N i).support ∧
      (∀ j ∈ D.support, j ≠ dm.1 →
        ν (residueScaledCoeff q D dm.1) < ν (residueScaledCoeff q D j)) ∧
      (∀ j ∈ (N i).support, j ≠ dm.2 →
        ν (residueScaledCoeff q (N i) dm.2) < ν (residueScaledCoeff q (N i) j)) := by
    obtain ⟨d, hd, hdmin, -⟩ := monomial_reduction_independent ν q D hD hq hConst hW
    obtain ⟨m, hm, hmmin, -⟩ := monomial_reduction_independent ν q (N i) (hN i) hq hConst hW
    exact ⟨(d, m), hd, hm, hdmin, hmmin⟩
  choose dm hdm using hex
  have hE := normalized_label_exponents ν L hL T hTn q hq hConst hW hCarry
    (fun i => (dm i).1) (fun i => (dm i).2) (fun i => hc.ratio_anchor i) hdm i
  obtain ⟨h1, h2, h3, h4⟩ := hdm i
  exact ⟨hatIncAt_eq_cramer (k := k) L q _ _, (dm i).1, h1, (dm i).2, h2, h3, h4, hE⟩

/-- **Lemma 2.42.** Let `L` be a label with anchor set `𝒜` and `q ∈ Par_ω(L)`. Then `L` is
consistent with respect to `ω` if and only if `Inc_𝒜(q)` is invertible and (2.43) holds. If `L`
is consistent, the minimum in (2.43) is attained uniquely at `a = a(p)`, and for each nonanchor
position `p` the lowest term of `Inc^(q)_{p,a(p)}` is `c q^{𝓔_p}` for some `c ∈ 𝕜^×`. -/
theorem consistent_terms (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i))) :
    (IsConsistentLabel a a' z ν L T ↔
      IsUnit ((paramMatrix a a' z q).submatrix (anchorRows z L) id).det ∧
        AnchorGraphbounds a a' z ν L T q) ∧
    (IsConsistentLabel a a' z ν L T →
      (∀ p : LowerPos n, ∀ j, j ≠ labelCol hL p → ν (T p.row p.col) <
        ν (hatIncAt a a' z L q p j) + ν (T (anchorRows z L j).row (anchorRows z L j).col)) ∧
      ∀ i, HasLabelLowestTerm (k := k) ν L hL q i) := by
  have hiff := isConsistentLabel_iff_graphbounds ν T hL hTn hω hConst q hq hCarry
  refine ⟨hiff, fun h => ?_⟩
  obtain ⟨hU, hmin⟩ := hiff.mp h
  have hc := labelConsistentAt_of_graphbounds ν T hL hTn hω hConst q hq hCarry hU hmin
  exact ⟨fun p => (graphbounds_unique_min ν T hL hTn q hU hc p).2,
    graphbounds_lowest_term ν T hL hTn hω hConst q hq hCarry hc⟩

/-- At a point `q ∈ Par_ω(L)`, consistency (Definition 2.38) is the Cramer form
`LabelConsistentAt` of consistency at `q`. -/
theorem isConsistentLabel_iff_labelConsistentAt (hL : L.IsLabel z)
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (q : σ → K) (hq : ∀ i, q i ≠ 0)
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (q i))) :
    IsConsistentLabel a a' z ν L T ↔ LabelConsistentAt (k := k) ν L hL T q := by
  have hiff := isConsistentLabel_iff_graphbounds (k := k) ν T hL hTn hω hConst q hq hCarry
  refine ⟨fun h => ?_, fun hc => hiff.mpr ?_⟩
  · obtain ⟨hU, hmin⟩ := hiff.mp h
    exact labelConsistentAt_of_graphbounds ν T hL hTn hω hConst q hq hCarry hU hmin
  · have hW : LinearIndependent ℚ (fun i => val0 ν (q i)) :=
      (anchorParam_values_independent ν T hL hω q hCarry
        (fun j => T (anchorRows z L j).row (anchorRows z L j).col) fun _ => rfl).comp
        Sum.inr Sum.inr_injective
    have hAI := algebraicIndependent_of_indep_values ν q hq hConst hW
    have hU : IsUnit ((paramMatrix a a' z q).submatrix (anchorRows z L) id).det := by
      rw [isUnit_iff_ne_zero, ← aeval_anchorDetOver (k := k) L q]
      exact fun h0 => hc.anchorDet_ne ((algebraicIndependent_iff.mp hAI) _ h0)
    let t : AllowedPos z → K := fun j => T (anchorRows z L j).row (anchorRows z L j).col
    have h : LabelConsistentAt (k := k) ν L hL T q ↔
        ∀ e : LowerPos n, ν ((hatIncAt a a' z L q *ᵥ t) e) = ν (T e.row e.col) :=
      labelConsistentAt_iff_anchorGraph_value (k := k) ν L hL T hTn hω q hq hConst hCarry t
        (fun j => hTn _) (fun j => rfl) hU
    refine ⟨hU, fun p => ?_⟩
    rw [← hatIncAt_mulVec_value ν T hL hω hConst q hq hCarry t (fun j => hTn _) (fun j => rfl) p]
    exact h.mp hc p

/-- `Lab_ω(w)` is the set `valuationConsistentLabels` of labels consistent in the Cramer form at
some point of their fiber. -/
theorem consistentLabelsWrt_eq_valuation
    (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0) :
    consistentLabelsWrt a a' z ν T = valuationConsistentLabels (a := a) (a' := a') (z := z)
      (k := k) ν T := by
  ext L'
  rw [mem_consistentLabelsWrt, mem_valuationConsistentLabels]
  constructor
  · rintro ⟨hL, h⟩
    obtain ⟨⟨r, hr, hCr⟩, -⟩ := id h
    exact ⟨hL, r, hr, hCr,
      (isConsistentLabel_iff_labelConsistentAt ν T hL hTn hω hConst r hr hCr).mp h⟩
  · rintro ⟨hL, r, hr, hCr, hc⟩
    exact ⟨hL, (isConsistentLabel_iff_labelConsistentAt ν T hL hTn hω hConst r hr hCr).mpr hc⟩

end Counting
