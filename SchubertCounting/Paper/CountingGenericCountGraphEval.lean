module

public import SchubertCounting.Paper.CountingCharTwoGraph
public import SchubertCounting.Paper.CountingResidueIndependentCount
public import SchubertCounting.Paper.CountingSpanRealLowest

/-! # Valued label consistency as a scalar graph value test -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial Matrix
variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {k K : Type} [Field k] [Field K] [Algebra k K]
local notation "Q" => Fin (numParams a a' z)
local notation "Lab" => Label n (numParams a a' z)

/-- Evaluate an integral scalar graph polynomial at the chart parameters and
the selected target entries. -/
noncomputable def evalLabelGraph (L : Lab) (T : Matrix (Fin n) (Fin n) K) (r : Q → K) :
    MvPolynomial (ScalarGraphVar a a' z) ℤ →+* K :=
  (aeval (R := k)
      (Sum.elim r (fun j => T (anchorRows z L j).row (anchorRows z L j).col))).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom k))

private theorem scalarGraphNum_sum (L : Lab) (e : LowerPos n) :
    scalarGraphNum a a' z L e =
      ∑ j : AllowedPos z, rename Sum.inl (cramerNumZ a a' z L e j) * X (Sum.inr j) := by
  let ρ : MvPolynomial Q ℤ →+* MvPolynomial (ScalarGraphVar a a' z) ℤ := (rename Sum.inl).toRingHom
  let M := formalMatZ a a' z
  let S := M.submatrix (anchorRows z L) id
  change (((M.map ρ) * (S.map ρ).adjugate) *ᵥ fun j => X (Sum.inr j)) e = _
  have ha : (S.map ρ).adjugate = S.adjugate.map ρ := (ρ.map_adjugate S).symm
  rw [ha, ← Matrix.map_mul]
  rfl

private theorem evalLabelGraph_rename_inl (L : Lab) (T : Matrix (Fin n) (Fin n) K) (r : Q → K)
    (P : MvPolynomial Q ℤ) :
    evalLabelGraph (k := k) L T r (rename Sum.inl P) = aeval r (P.map (Int.castRingHom k)) := by
  let x : ScalarGraphVar a a' z → K := Sum.elim r
    (fun j => T (anchorRows z L j).row (anchorRows z L j).col)
  change aeval x ((rename Sum.inl P).map (Int.castRingHom k)) = _
  rw [map_rename, aeval_rename]
  rfl

private theorem evalLabelGraph_X_inr (L : Lab) (T : Matrix (Fin n) (Fin n) K) (r : Q → K)
    (j : AllowedPos z) :
    evalLabelGraph (k := k) L T r (X (Sum.inr j)) =
      T (anchorRows z L j).row (anchorRows z L j).col := by
  let x : ScalarGraphVar a a' z → K := Sum.elim r
    (fun j => T (anchorRows z L j).row (anchorRows z L j).col)
  change aeval x ((X (Sum.inr j)).map (Int.castRingHom k)) = _
  rw [map_X, aeval_X]
  rfl

/-- Evaluating the scalar graph denominator recovers the anchor determinant. -/
theorem evalLabelGraph_den (L : Lab) (T : Matrix (Fin n) (Fin n) K) (r : Q → K) :
    evalLabelGraph (k := k) L T r (scalarGraphDen a a' z L) =
      aeval r (anchorDetOver a a' z k L) := by
  rw [scalarGraphDen_eq_rename, evalLabelGraph_rename_inl]
  rfl

/-- Evaluating the numerator recovers the sum of the Cramer terms. -/
theorem evalLabelGraph_num (L : Lab) (T : Matrix (Fin n) (Fin n) K) (r : Q → K) (e : LowerPos n) :
    evalLabelGraph (k := k) L T r (scalarGraphNum a a' z L e) =
      ∑ j, aeval r (cramerNumOver a a' z k L e j) *
          T (anchorRows z L j).row (anchorRows z L j).col := by
  rw [scalarGraphNum_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, evalLabelGraph_rename_inl, evalLabelGraph_X_inr]
  rfl

private theorem cramer_eval_anchor (L : Lab) (r : Q → K) (i j : AllowedPos z) :
    aeval r (cramerNumOver a a' z k L (anchorRows z L i) j) =
      if i = j then aeval r (anchorDetOver a a' z k L) else 0 := by
  classical
  let M := paramMatrix a a' z r
  let B := M.submatrix (anchorRows z L) id
  rw [aeval_cramerNumOver, aeval_anchorDetOver]
  change (B * B.adjugate) i j = if i = j then B.det else 0
  rw [Matrix.mul_adjugate]
  simp [Matrix.one_apply]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

/-- Consistency means that the scalar graph reproduces the target values when
its independent anchor coordinates are set to the target anchors. -/
theorem labelConsistentAt_iff_scalarGraph_values
    (ν : AddValuation K (WithTop Γ)) (L : Lab) (hL : L.IsLabel z)
    (T : Matrix (Fin n) (Fin n) K) (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (r : Q → K) (hr : ∀ i, r i ≠ 0) (hConst : ∀ c : k, c ≠ 0 → ν (algebraMap k K c) = 0)
    (hω : LinearIndependent ℚ (fun e : LowerPos n => val0 ν (T e.row e.col)))
    (hCarry : LabelCarriesValues L (fun e : LowerPos n => val0 ν (T e.row e.col))
      (fun i => val0 ν (r i))) :
    LabelConsistentAt (k := k) ν L hL T r ↔
      evalLabelGraph (k := k) L T r (scalarGraphDen a a' z L) ≠ 0 ∧
        ∀ e, ν (evalLabelGraph (k := k) L T r (scalarGraphNum a a' z L e) /
          evalLabelGraph (k := k) L T r (scalarGraphDen a a' z L)) = ν (T e.row e.col) := by
  classical
  let g (e : LowerPos n) := T e.row e.col
  let J := anchorRows z L
  let D := anchorDetOver a a' z k L
  let v := aeval r D
  let C (e : LowerPos n) (j : AllowedPos z) := aeval r (cramerNumOver a a' z k L e j) / v
  let S (e : LowerPos n) := ∑ j, C e j * g (J j)
  let ω (e : LowerPos n) := val0 ν (g e)
  let W (i : Q) := val0 ν (r i)
  have hI : LinearIndependent ℚ (Sum.elim (ω ∘ J) W) :=
      Label.anchorParamValues_independent hL ω W hω hCarry
  have hW : LinearIndependent ℚ W := hI.comp Sum.inr Sum.inr_injective
  have halg := algebraicIndependent_of_indep_values ν r hr hConst hW
  have hv : v ≠ 0 ↔ D ≠ 0 := map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp halg)
  have hSum (e) : evalLabelGraph (k := k) L T r (scalarGraphNum a a' z L e) /
      evalLabelGraph (k := k) L T r (scalarGraphDen a a' z L) = S e := by
    rw [evalLabelGraph_den, evalLabelGraph_num, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    exact (div_mul_eq_mul_div _ _ _).symm
  have hNorm (e j) : labelCramerRatio k L T r e j = (C e j * g (J j)) / g e := by
    unfold labelCramerRatio
    change g (J j) / g e * C e j = _
    rw [div_mul_eq_mul_div, mul_comm (g (J j))]
  have hCoset (e) :
      val0 ν (g e) - val0 ν (g (J (labelCol hL e))) ∈ Submodule.span ℚ (Set.range W) := by
    rw [show J (labelCol hL e) = L.anchor e from anchorRows_labelCol hL e]
    change ω e - ω (L.anchor e) ∈ Submodule.span ℚ (Set.range W)
    rw [hCarry e]
    apply Submodule.sum_mem
    intro j _
    simpa only [Int.cast_smul_eq_zsmul] using (Submodule.span ℚ (Set.range W)).smul_mem
      (L.row e j : ℚ) (Submodule.subset_span (Set.mem_range_self j))
  constructor
  · intro h
    have hV := hv.mpr h.anchorDet_ne
    refine ⟨by rw [evalLabelGraph_den]; exact hV, fun e => ?_⟩
    rw [hSum]
    by_cases he : L.anchor e = e
    · obtain ⟨j, hj⟩ := exists_anchorRows hL.card_anchor he
      have hS : S (J j) = g (J j) := by
        have hd : aeval r (anchorDetOver a a' z k L) ≠ 0 := hV
        change (∑ i, aeval r (cramerNumOver a a' z k L (anchorRows z L j) i) /
          aeval r (anchorDetOver a a' z k L) * g (J i)) = g (J j)
        simp only [cramer_eval_anchor]
        rw [Finset.sum_eq_single j]
        · simp [hd]
        · intro i _ hi
          simp [Ne.symm hi]
        · simp
      rw [← hj]
      exact congrArg ν hS
    obtain ⟨i, rfl⟩ := L.exists_nonAnchorAt hL.card_nonAnchor he
    let e := L.nonAnchorAt hL.card_nonAnchor i
    let j₀ := labelCol hL e
    have h₀ := h.ratio_anchor i
    have ho := h.ratio_other i
    change ν (labelCramerRatio k L T r e j₀) = 0 at h₀
    rw [hNorm] at h₀
    have he' : ν (C e j₀ * g (J j₀)) = ν (g e) := by
      change ν.toValuation ((C e j₀ * g (J j₀)) / g e) = 1 at h₀
      rw [ν.toValuation.map_div, div_eq_one_iff_eq (ν.toValuation.pos_iff.mpr (hTn e)).ne'] at h₀
      exact h₀
    have hlt (j : AllowedPos z) (hj : j ≠ j₀) :
        ν (C e j₀ * g (J j₀)) < ν (C e j * g (J j)) := by
      have h' := ho j hj
      rw [hNorm] at h'
      change ν.toValuation ((C e j * g (J j)) / g e) < 1 at h'
      rw [ν.toValuation.map_div, div_lt_one₀ (ν.toValuation.pos_iff.mpr (hTn e))] at h'
      rw [he']
      exact h'
    have hsum : ν (S e) = ν (C e j₀ * g (J j₀)) := by
      apply ν.toValuation.map_sum_eq_of_lt (s := Finset.univ) (f := fun j => C e j * g (J j))
        (Finset.mem_univ j₀)
      intro j hj
      exact hlt j (by simpa using hj)
    exact hsum.trans he'
  · rintro ⟨hd, h⟩
    rw [evalLabelGraph_den] at hd
    have hC (e j) : C e j ∈ IntermediateField.adjoin k (Set.range r) :=
      (IntermediateField.mem_adjoin_range_iff k r _).mpr ⟨cramerNumOver a a' z k L e j, D, rfl⟩
    have hval (e) : ν (S e) = ν (g e) := by
      rw [← hSum e]
      exact h e
    have hRatio (e) :
        ν (labelCramerRatio k L T r e (labelCol hL e)) = 0 ∧
        ∀ j, j ≠ labelCol hL e → 0 < ν (labelCramerRatio k L T r e j) := by
      have hs : S e ≠ 0 := ν.ne_top_iff.mp ((hval e).trans_ne (ν.ne_top_iff.mpr (hTn e)))
      have he : val0 ν (S e) = val0 ν (g e) := congrArg (fun x : WithTop Γ => x.untopD 0) (hval e)
      obtain ⟨h₁, h₂⟩ := normalized_anchor_sum_values ν r (g ∘ J) hr (fun j => hTn (J j))
        hConst hI hs (labelCol hL e) (he.symm ▸ hCoset e) (C e) (hC e) rfl
      have hnorm (j) : ν ((C e j * g (J j)) / g e) = ν ((C e j * g (J j)) / S e) := by
        rw [ν.map_div, ν.map_div, hval]
      exact ⟨by rw [hNorm, hnorm]; exact h₁, fun j hj => by rw [hNorm, hnorm]; exact h₂ j hj⟩
    exact ⟨hv.mp hd, fun i => (hRatio _).1, fun i => (hRatio _).2⟩

end Counting
