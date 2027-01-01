module

public import SchubertCounting.Paper.CountingResidueLabelCount
public import SchubertCounting.Paper.CountingSpanRealLowest
public import SchubertCounting.Paper.CountingVectorsCostsInt

/-! # Compatibility of the complex graph tests with the valued chart equations -/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA MvPolynomial

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {K : Type} [Field K] [Algebra ℂ K]
local notation "σ" => Fin (numParams a a' z)

/-- At the specified scaling tuple, the Cramer ratio has the value of the
corresponding real graph test used to select the complex labels. -/
theorem labelCramerRatio_eq_realLabelHatValue
    (ν : AddValuation K (WithTop ℝ)) (hRes : ComplexResidue ν)
    (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (T : Matrix (Fin n) (Fin n) K) (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (δ : ℝ) (ω : LowerPos n → Fin b → ℚ)
    (hω : ∀ e : LowerPos n, val0 ν (T e.row e.col) = realPriority δ b (ω e))
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hW : LinearIndependent ℚ (fun i => val0 ν (r i)))
    (hValues : ∀ i, val0 ν (r i) = realPriority δ b (L.values ω i))
    (hD : anchorDet a a' z L ≠ 0) (e : LowerPos n) (j : AllowedPos z) :
    ν (labelCramerRatio ℂ L T r e j) = realLabelHatValue a a' z δ ω L e j := by
  classical
  let D := anchorDet a a' z L
  let N := cramerNum a a' z L e j
  let t := anchorRows z L j
  have hDo : anchorDetOver a a' z ℂ L = D := anchorDetZ_map a a' z L
  have hNo : cramerNumOver a a' z ℂ L e j = N := cramerNumZ_map a a' z L e j
  have hEval (P : MvPolynomial σ ℂ) (hP : P ≠ 0) :
      aeval r P ≠ 0 ∧ val0 ν (aeval r P) = realLabelPolyValue δ (L.values ω) P := by
    obtain ⟨hn, he⟩ := aeval_realPolyValue hRes hr hW hP
    exact ⟨hn, he.trans (by rw [← realPolyValue_eq_gauss, funext hValues, realLabelPolyValue])⟩
  obtain ⟨hDz, hDval⟩ := hEval D hD
  rw [labelCramerRatio, hDo, hNo, realLabelHatValue]
  change ν ((T t.row t.col / T e.row e.col) * (aeval r N / aeval r D)) =
    if N = 0 then ⊤ else _
  split_ifs with hN
  · rw [hN, map_zero, zero_div, mul_zero, ν.map_zero]
  · obtain ⟨hNz, hNval⟩ := hEval N hN
    rw [← coe_val0 ν (mul_ne_zero (div_ne_zero (hTn t) (hTn e)) (div_ne_zero hNz hDz)),
      val0_mul ν (div_ne_zero (hTn t) (hTn e)) (div_ne_zero hNz hDz),
      val0_div_eq ν (hTn t) (hTn e), val0_div_eq ν hNz hDz,
      hDval, hNval, hω t, hω e, monoVal_eq hL, WithTop.coe_inj]
    change realPriority δ b (ω t) - realPriority δ b (ω e) +
      (realLabelPolyValue δ (L.values ω) N - realLabelPolyValue δ (L.values ω) D) = _
    abel

/-- The complex consistency test gives exactly the inequalities for the local
residue count. -/
theorem labelConsistentAt_of_realLabelConsistent
    (ν : AddValuation K (WithTop ℝ)) (hRes : ComplexResidue ν)
    (L : Label n (numParams a a' z)) (hL : L.IsLabel z)
    (T : Matrix (Fin n) (Fin n) K) (hTn : ∀ e : LowerPos n, T e.row e.col ≠ 0)
    (δ : ℝ) (hδ : Transcendental ℚ δ) (ω : LowerPos n → Fin b → ℚ) (hω : LinearIndependent ℚ ω)
    (hTV : ∀ e : LowerPos n, val0 ν (T e.row e.col) = realPriority δ b (ω e))
    (r : σ → K) (hr : ∀ i, r i ≠ 0)
    (hValues : ∀ i, val0 ν (r i) = realPriority δ b (L.values ω i))
    (hC : RealLabelConsistent a a' z δ ω L) :
    LabelConsistentAt (k := ℂ) ν L hL T r := by
  have hW : LinearIndependent ℚ (fun i => val0 ν (r i)) := by
    rw [funext hValues]
    exact (Label.linearIndependent_values hL hω).map' _
      (LinearMap.ker_eq_bot.mpr (realPriority_injective hδ b))
  have he := labelCramerRatio_eq_realLabelHatValue ν hRes L hL T hTn δ ω hTV r hr hW hValues hC.1
  refine ⟨(anchorDetZ_map a a' z L).trans_ne hC.1, ?_, ?_⟩
  · intro i
    let p := L.nonAnchorAt hL.card_nonAnchor i
    change ν (labelCramerRatio ℂ L T r p (labelCol hL p)) = 0
    rw [he]
    exact (hC.2 p (labelCol hL p)).1 (anchorRows_labelCol hL p)
  · intro i j
    let p := L.nonAnchorAt hL.card_nonAnchor i
    change j ≠ labelCol hL p → 0 < ν (labelCramerRatio ℂ L T r p j)
    intro h
    rw [he]
    exact (hC.2 p j).2 (fun h' => h (anchorRows_injective hL.card_anchor
      (h'.trans (anchorRows_labelCol hL p).symm)))

end Counting
