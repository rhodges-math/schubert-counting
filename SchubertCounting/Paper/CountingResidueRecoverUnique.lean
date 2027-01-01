module

public import SchubertCounting.Paper.CountingResidueRecoverCosets

/-! # Uniqueness of a label for a given value tuple -/

@[expose] public section

namespace Counting

open Matrix Submodule

variable {Γ : Type*} [AddCommGroup Γ] [Module ℚ Γ]
variable {n d : ℕ} {z : Equiv.Perm (Fin n)} {L L' : Label n d}

/-- The integer exponent-row equations specify the claimed parameter values of a
label relative to the target values. -/
def LabelCarriesValues (L : Label n d) (ω : LowerPos n → Γ) (W : Fin d → Γ) : Prop :=
  ∀ e, ω e - ω (L.anchor e) = ∑ j, L.row e j • W j

/-- A carrying label has the same anchors as the canonical coset partition. -/
theorem label_anchor_eq_cosetAnchor (hL : L.IsLabel z) (ω : LowerPos n → Γ) (W : Fin d → Γ)
    (hω : LinearIndependent ℚ ω) (hC : LabelCarriesValues L ω W) :
    L.anchor = cosetAnchor ω W := by
  have hInd := Label.anchorParamValues_independent hL ω W hω hC
  have hCoset (e : LowerPos n) : LabelSameCoset ω W e (L.anchor e) := by
    change ω e - ω (L.anchor e) ∈ span ℚ (Set.range W)
    rw [hC e]
    apply Submodule.sum_mem
    intro j _
    simpa only [Int.cast_smul_eq_zsmul] using
      (span ℚ (Set.range W)).smul_mem (L.row e j : ℚ) (subset_span (Set.mem_range_self j))
  have hEqual {e f : LowerPos n} (h : LabelSameCoset ω W e f) : L.anchor e = L.anchor f := by
    obtain ⟨i, hi⟩ := exists_anchorRows hL.card_anchor (hL.anchor_anchor e)
    obtain ⟨j, hj⟩ := exists_anchorRows hL.card_anchor (hL.anchor_anchor f)
    have hJ : LabelSameCoset ω W (anchorRows z L i) (anchorRows z L j) := by
      rw [hi, hj]
      exact LabelSameCoset.trans ω W (LabelSameCoset.symm ω W (hCoset e))
        (LabelSameCoset.trans ω W h (hCoset f))
    have he : i = j :=
      anchors_eq_of_value_cosets hInd (Submodule.zero_mem _) hJ
      (by simp only [Function.comp_apply]; abel)
    exact hi.symm.trans ((congrArg (anchorRows z L) he).trans hj)
  funext e
  apply le_antisymm
  · rw [← hEqual (cosetAnchor_same ω W e)]
    exact hL.anchor_le _
  · exact cosetAnchor_le ω W (LabelSameCoset.symm ω W (hCoset e))

/-- An independent target value family and a single parameter value tuple determine
the carrying label uniquely. -/
theorem label_eq_of_carries_same_values (hL : L.IsLabel z) (hL' : L'.IsLabel z)
    (ω : LowerPos n → Γ) (W : Fin d → Γ) (hω : LinearIndependent ℚ ω)
    (hC : LabelCarriesValues L ω W) (hC' : LabelCarriesValues L' ω W) : L = L' := by
  have ha : L.anchor = L'.anchor :=
    (label_anchor_eq_cosetAnchor hL ω W hω hC).trans
      (label_anchor_eq_cosetAnchor hL' ω W hω hC').symm
  have hInd := Label.anchorParamValues_independent hL ω W hω hC
  have hW : LinearIndependent ℤ W := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr
    (hInd.comp Sum.inr Sum.inr_injective)
  have hr : L.row = L'.row := by
    funext e i
    have hs : ∑ j, (L.row e j - L'.row e j) • W j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr
        ((hC e).symm.trans ((congrArg (fun A => ω e - ω (A e)) ha).trans (hC' e)))
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hW _ hs) i)
  cases L
  cases L'
  simpa only [Label.mk.injEq] using And.intro ha hr

/-- A label with nonsingular exponent matrix specifies at most one parameter value
tuple for a fixed target value family. -/
theorem label_values_eq_of_carries (hL : L.IsLabel z) (ω : LowerPos n → Γ)
    (W U : Fin d → Γ) (hW : LabelCarriesValues L ω W) (hU : LabelCarriesValues L ω U) :
    W = U := by
  let A := L.exponentMatrix.map (Int.castRingHom ℚ)
  let Z (i : Fin d) := W i - U i
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr
    ((RingHom.map_det (Int.castRingHom ℚ) L.exponentMatrix).symm.trans_ne
      (Int.cast_ne_zero.mpr hL.det_ne))
  have hSum (i : Fin d) : ∑ j, A i j • Z j = 0 := by
    let e := L.nonAnchorAt hL.card_nonAnchor i
    have he : ∑ j, L.row e j • W j = ∑ j, L.row e j • U j := (hW e).symm.trans (hU e)
    simp only [A, Matrix.map_apply, Label.exponentMatrix_apply hL, Z, Int.coe_castRingHom,
      Int.cast_smul_eq_zsmul, smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  funext i
  apply sub_eq_zero.mp
  change Z i = 0
  calc
    Z i = ∑ j, (1 : Matrix (Fin d) (Fin d) ℚ) i j • Z j := by simp [Matrix.one_apply]
    _ = ∑ j, (A⁻¹ * A) i j • Z j := by rw [Matrix.nonsing_inv_mul A hA]
    _ = ∑ k, A⁻¹ i k • (∑ j, A k j • Z j) := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp only [hSum, smul_zero, Finset.sum_const_zero]

end Counting
