module

public import SchubertCounting.Paper.CountingSpanRealLabelScaling
public import SchubertCounting.Paper.CountingFormulaLift

/-! # Normalized anchor equations over the real-valued generic field -/

@[expose] public section

namespace Counting

open MvPolynomial Finset

variable {K : Type*} [Field K] [Algebra ℂ K] {ν : AddValuation K (WithTop ℝ)}
variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {ω : LowerPos n → Fin b → ℚ} {δ : ℝ}
variable {L : Label n (numParams a a' z)}
variable {T : Matrix (Fin n) (Fin n) K}

local notation "σ" => Fin (numParams a a' z)

/-- Data that normalizes the anchor equations for a single label. -/
structure RealLabelEquations (hv : ComplexResidue ν) (δ : ℝ) (ω : LowerPos n → Fin b → ℚ)
    (L : Label n (numParams a a' z)) (T : Matrix (Fin n) (Fin n) K) (q : σ → K)
    extends RealLabelScaling (a := a) (a' := a') (z := z) hv δ ω L q where
  /-- The anchor map, row matrix and its determinant satisfy the label axioms. -/
  isLabel : L.IsLabel z
  /-- The real-valued anchor graph obeys the consistency inequalities. -/
  consistent : RealLabelConsistent a a' z δ ω L
  /-- The target entries have the prescribed real values. -/
  target_value (e : LowerPos n) : ν (T e.row e.col) = ↑(realPriority δ b (ω e))

namespace RealLabelEquations

variable {q : Fin (numParams a a' z) → K} {hv : ComplexResidue ν}
variable (B : RealLabelEquations (a := a) (a' := a') (z := z) hv δ ω L T q)

include B in
/-- Every target entry belongs to the finite part of the value group. -/
theorem target_ne_zero (e : LowerPos n) : T e.row e.col ≠ 0 := by
  intro h
  have he := B.target_value e
  rw [h, AddValuation.map_zero] at he
  exact WithTop.top_ne_coe he

/-- The scalar left after dividing both sides of one Cramer term by the leading
denominator and target scalars. -/
noncomputable def ratio (e : LowerPos n) (f : AllowedPos z) (hN : cramerNum a a' z L e f ≠ 0) :
    K :=
  (B.numerator e f hN).factor * T (anchorRows z L f).row (anchorRows z L f).col /
    (B.denominator.factor * T e.row e.col)

/-- The value of the ratio is the graph-entry value used for consistency. -/
theorem ratio_value (e : LowerPos n) (f : AllowedPos z) (hN : cramerNum a a' z L e f ≠ 0) :
    ν (B.ratio e f hN) = realLabelHatValue a a' z δ ω L e f := by
  rw [ratio, AddValuation.map_div, AddValuation.map_mul, AddValuation.map_mul,
    ← coe_val0 ν (B.numerator e f hN).factor_ne, ← coe_val0 ν B.denominator.factor_ne,
    B.numerator_value, B.denominator_value, B.target_value, B.target_value]
  simp only [realLabelHatValue, hN, ↓reduceIte, monoVal_eq B.isLabel]
  change (↑(realLabelPolyValue δ (L.values ω) (cramerNum a a' z L e f) +
      realPriority δ b (ω (anchorRows z L f)) -
      (realLabelPolyValue δ (L.values ω) (anchorDet a a' z L) +
        realPriority δ b (ω e))) : WithTop ℝ) = _
  exact congrArg (fun x : ℝ => (↑x : WithTop ℝ)) (by ring)

/-- Every ratio of a nonzero Cramer term is integral. -/
noncomputable def ratioInt (e : LowerPos n) (f : AllowedPos z)
    (hN : cramerNum a a' z L e f ≠ 0) : valInt ν :=
  ⟨B.ratio e f hN, by
    change 0 ≤ ν (B.ratio e f hN)
    rw [B.ratio_value]
    by_cases he : anchorRows z L f = L.anchor e
    · rw [(B.consistent.2 e f).1 he]
    · exact ((B.consistent.2 e f).2 he).le⟩

/-- The anchor's numerator is a nonzero polynomial by real consistency. -/
theorem anchor_num_ne_zero (e : LowerPos n) :
    cramerNum a a' z L e (labelCol B.isLabel e) ≠ 0 := by
  intro h
  have he := (B.consistent.2 e (labelCol B.isLabel e)).1 (anchorRows_labelCol B.isLabel e)
  simp only [realLabelHatValue, h, ↓reduceIte] at he
  exact WithTop.top_ne_zero he

/-- The surviving coefficient on the right side of the reduced equation. -/
noncomputable def anchorCoefficient (e : LowerPos n) : ℂ :=
  hv.residue (B.ratioInt e (labelCol B.isLabel e) (B.anchor_num_ne_zero e))

/-- The distinguished ratio has value zero and a nonzero residue. -/
theorem anchorCoefficient_ne_zero (e : LowerPos n) : B.anchorCoefficient e ≠ 0 := by
  rw [anchorCoefficient, ne_eq, hv.residue_eq_zero_iff]
  change ¬ 0 < ν (B.ratio e (labelCol B.isLabel e) (B.anchor_num_ne_zero e))
  rw [B.ratio_value, (B.consistent.2 e (labelCol B.isLabel e)).1
    (anchorRows_labelCol B.isLabel e)]
  exact lt_irrefl 0

/-- All the other ratios reduce to zero. -/
theorem residue_ratioInt_eq_zero (e : LowerPos n) (f : AllowedPos z)
    (hf : f ≠ labelCol B.isLabel e) (hN : cramerNum a a' z L e f ≠ 0) :
    hv.residue (B.ratioInt e f hN) = 0 := by
  rw [hv.residue_eq_zero_iff]
  change 0 < ν (B.ratio e f hN)
  rw [B.ratio_value]
  apply (B.consistent.2 e f).2
  exact fun he => hf (anchorRows_injective B.isLabel.card_anchor
    (he.trans (anchorRows_labelCol B.isLabel e).symm))

open Classical in
/-- The integral polynomial contribution of a Cramer numerator to the normalized equation. -/
noncomputable def term (e : LowerPos n) (f : AllowedPos z) :
    MvPolynomial σ (valInt ν) :=
  if hN : cramerNum a a' z L e f ≠ 0 then
    C (B.ratioInt e f hN) * (B.numerator e f hN).normalized
  else 0

/-- The integral polynomial whose vanishing imposes a scaled Cramer equation. -/
noncomputable def equation (e : LowerPos n) : MvPolynomial σ (valInt ν) :=
  B.denominator.normalized - ∑ f, B.term e f

/-- The reduced equation is a binomial, with only the distinguished anchor contributing. -/
theorem equation_reduction (e : LowerPos n) :
    (B.equation e).map hv.residue =
      torusPoly 1 (B.anchorCoefficient e) (lowExp (L.values ω) (anchorDet a a' z L))
        (lowExp (L.values ω) (cramerNum a a' z L e (labelCol B.isLabel e))) := by
  classical
  rw [equation, map_sub, B.denominator.normalized_red, map_sum,
    Finset.sum_eq_single (labelCol B.isLabel e)]
  · rw [torusPoly, term, dite_eq_left (B.anchor_num_ne_zero e), map_mul, map_C,
      (B.numerator e (labelCol B.isLabel e) (B.anchor_num_ne_zero e)).normalized_red,
      C_mul_monomial, mul_one]
    rfl
  · intro f _ hf
    by_cases hN : cramerNum a a' z L e f ≠ 0
    · rw [term, dite_eq_left hN, map_mul, map_C, B.residue_ratioInt_eq_zero e f hf hN,
        map_zero, zero_mul]
    · rw [term, dite_eq_right hN, map_zero]
  · simp

end RealLabelEquations

end Counting
