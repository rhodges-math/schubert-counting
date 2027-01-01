module

public import SchubertCounting.Paper.CountingCharTwoRealSupport
public import SchubertCounting.Paper.CountingPerturbCompareField
public import SchubertCounting.Paper.CountingCharTwoShiftCosts

/-! # The least Cramer value detects real label consistency -/

@[expose] public section

namespace Counting

open MvPolynomial Finset Set GaussSeries

variable {n b : ℕ} (a a' z : Equiv.Perm (Fin n))
variable (δ : ℝ) (ω : LowerPos n → Fin b → ℚ) (L : Label n (numParams a a' z))

/-- A Cramer term contributes its numerator value plus its anchor value. -/
noncomputable def scalarRealRowCost (e : LowerPos n) (j : AllowedPos z) : WithTop ℝ :=
  weightedGauss (genericCoefficientValue ℝ) (gaussCosts (realPriority δ b ∘ L.values ω))
    (cramerNum a a' z L e j) + ↑(realPriority δ b (ω (anchorRows z L j)))

/-- At a nonzero polynomial the raw value is the finite real support minimum. -/
theorem weightedGauss_eq_realLabelPolyValue (W : Fin (numParams a a' z) → Fin b → ℚ)
    {p : MvPolynomial (Fin (numParams a a' z)) ℂ} (hp : p ≠ 0) :
    weightedGauss (genericCoefficientValue ℝ) (gaussCosts (realPriority δ b ∘ W)) p =
      ↑(realLabelPolyValue δ W p) := by
  let c := gaussCosts (realPriority δ b ∘ W)
  obtain ⟨m, hm, he⟩ := exists_weightedGauss_eq (genericCoefficientValue ℝ) c hp
  change weightedGauss (genericCoefficientValue ℝ) c p =
    ↑((weightedGauss (genericCoefficientValue ℝ) c p).untopD 0)
  rw [he, weightedTerm, genericCoefficientValue_ne_zero (mem_support_iff.mp hm), zero_add,
    WithTop.untopD_coe]

/-- A real polynomial value lies in the span of the real parameter costs. -/
theorem realLabelPolyValue_mem_parameterSpan (W : Fin (numParams a a' z) → Fin b → ℚ)
    (p : MvPolynomial (Fin (numParams a a' z)) ℂ) :
    realLabelPolyValue δ W p ∈ Submodule.span ℚ (range (realPriority δ b ∘ W)) := by
  let c := gaussCosts (realPriority δ b ∘ W)
  by_cases hp : p = 0
  · simp [hp, realLabelPolyValue]
  obtain ⟨m, hm, he⟩ := exists_weightedGauss_eq (genericCoefficientValue ℝ) c hp
  change (weightedGauss (genericCoefficientValue ℝ) c p).untopD 0 ∈ _
  rw [he, weightedTerm, genericCoefficientValue_ne_zero (mem_support_iff.mp hm), zero_add,
    WithTop.untopD_coe]
  exact gaussCosts_mem_submodule _ (fun j => Submodule.subset_span (mem_range_self j)) m

/-- The row minimum equals the prescribed real target value after removing the
common denominator precisely when the proposed label is consistent. -/
theorem realLabelConsistent_iff_rowCosts (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ ω) (hδ : Transcendental ℚ δ) :
    RealLabelConsistent a a' z δ ω L ↔ anchorDet a a' z L ≠ 0 ∧
      ∀ e, univ.inf (scalarRealRowCost a a' z δ ω L e) =
        ↑(realPriority δ b (ω e) + realLabelPolyValue δ (L.values ω) (anchorDet a a' z L)) := by
  classical
  let f := realPriority δ b
  let U := f ∘ ω
  let W := f ∘ L.values ω
  let D := realLabelPolyValue δ (L.values ω) (anchorDet a a' z L)
  let R := scalarRealRowCost a a' z δ ω L
  let S := Submodule.span ℚ (range W)
  have hTest (e : LowerPos n) (j : AllowedPos z) :
      (realLabelHatValue a a' z δ ω L e j = 0 ↔ R e j = ↑(U e + D)) ∧
      (0 < realLabelHatValue a a' z δ ω L e j ↔ (↑(U e + D) : WithTop ℝ) < R e j) := by
    by_cases hz : cramerNum a a' z L e j = 0
    · have hr : R e j = ⊤ := by simp [R, scalarRealRowCost, hz]
      rw [hr, realLabelHatValue, ite_eq_left hz]
      exact ⟨iff_of_false (WithTop.top_ne_coe) (WithTop.top_ne_coe),
        iff_of_true (WithTop.coe_lt_top 0) (WithTop.coe_lt_top _)⟩
    have hv := weightedGauss_eq_realLabelPolyValue a a' z δ (L.values ω) hz
    simp only [realLabelHatValue, hz, ite_false, monoVal_eq hL, R, scalarRealRowCost, hv,
      ← WithTop.coe_add]
    change ((↑(_ - D + U (anchorRows z L j) - U e) : WithTop ℝ) = ↑(0 : ℝ) ↔
      (↑(_ + U (anchorRows z L j)) : WithTop ℝ) = ↑(U e + D)) ∧
      ((↑(0 : ℝ) : WithTop ℝ) < ↑(_ - D + U (anchorRows z L j) - U e) ↔
        (↑(U e + D) : WithTop ℝ) < ↑(_ + U (anchorRows z L j)))
    simp only [WithTop.coe_inj, WithTop.coe_lt_coe]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have hMap : S = (Submodule.span ℚ (range (L.values ω))).map f := by
    rw [Submodule.map_span, ← Set.range_comp]
  have hForce {e : LowerPos n} {j : AllowedPos z} (h : R e j = ↑(U e + D)) :
      anchorRows z L j = L.anchor e := by
    have hN : cramerNum a a' z L e j ≠ 0 := by
      intro hz
      have hr : R e j = ⊤ := by simp [R, scalarRealRowCost, hz]
      rw [hr] at h
      exact WithTop.top_ne_coe h
    let c := realLabelPolyValue δ (L.values ω) (cramerNum a a' z L e j)
    have he : c + U (anchorRows z L j) = U e + D := by
      change weightedGauss (genericCoefficientValue ℝ) (gaussCosts W) (cramerNum a a' z L e j) +
        ↑(U (anchorRows z L j)) = ↑(U e + D) at h
      rw [weightedGauss_eq_realLabelPolyValue a a' z δ (L.values ω) hN,
        ← WithTop.coe_add, WithTop.coe_inj] at h
      exact h
    have h₁ : U e - U (anchorRows z L j) ∈ S := by
      rw [show U e - U (anchorRows z L j) = c - D by linarith]
      exact S.sub_mem (realLabelPolyValue_mem_parameterSpan a a' z δ _ _)
        (realLabelPolyValue_mem_parameterSpan a a' z δ _ _)
    have hv : U e - U (L.anchor e) = f (rowVal (L.values ω) (L.row e)) := by
      have heq := congrArg f (monoVal_eq hL ω e)
      rw [monoVal, map_add] at heq
      change f (ω (L.anchor e)) + f (rowVal (L.values ω) (L.row e)) = f (ω e) at heq
      change f (ω e) - f (ω (L.anchor e)) = _
      linarith
    have h₂ : U e - U (L.anchor e) ∈ S := by
      rw [hv, hMap]
      exact Submodule.mem_map_of_mem (rowVal_mem_span _ _)
    have h₃ : f (ω (anchorRows z L j) - ω (L.anchor e)) ∈ S := by
      rw [map_sub, show f (ω (anchorRows z L j)) - f (ω (L.anchor e)) =
        (U e - U (L.anchor e)) - (U e - U (anchorRows z L j)) by
          change U (anchorRows z L j) - U (L.anchor e) = _
          abel]
      exact S.sub_mem h₂ h₁
    rw [hMap] at h₃
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp h₃
    have hh := realPriority_injective hδ b he
    exact anchor_eq_of_sub_mem_span hL hω (anchor_anchorRows hL.card_anchor j)
      (hL.anchor_anchor e) (hh ▸ hw)
  constructor
  · rintro ⟨hD, hrows⟩
    refine ⟨hD, fun e => ?_⟩
    obtain ⟨j, hj⟩ := exists_anchorRows hL.card_anchor (hL.anchor_anchor e)
    have hBase := (hTest e j).1.mp ((hrows e j).1 hj)
    apply le_antisymm ((Finset.inf_le (mem_univ j)).trans hBase.le)
    refine Finset.le_inf_iff.mpr fun k _ => ?_
    by_cases hk : anchorRows z L k = L.anchor e
    · exact ((hTest e k).1.mp ((hrows e k).1 hk)).ge
    · exact ((hTest e k).2.mp ((hrows e k).2 hk)).le
  · rintro ⟨hD, hrows⟩
    refine ⟨hD, fun e j => ⟨?_, ?_⟩⟩
    · intro hj
      have hn : (univ : Finset (AllowedPos z)).Nonempty := ⟨j, mem_univ _⟩
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf univ hn (R e)
      have hv : R e k = ↑(U e + D) := hk.symm.trans (hrows e)
      have heq : k = j := anchorRows_injective hL.card_anchor ((hForce hv).trans hj.symm)
      exact (hTest e j).1.mpr (heq ▸ hv)
    · intro hj
      have hl : (↑(U e + D) : WithTop ℝ) ≤ R e j :=
        (hrows e).symm ▸ (Finset.inf_le (mem_univ j))
      exact (hTest e j).2.mpr (lt_of_le_of_ne hl fun h => hj (hForce h.symm))

end Counting
