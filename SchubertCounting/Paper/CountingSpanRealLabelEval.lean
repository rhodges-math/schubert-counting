module

public import SchubertCounting.Paper.CountingSpanRealLabelEquations

/-! # Evaluation of the real label equations in extension fields -/

@[expose] public section

namespace Counting

open MvPolynomial Finset BruhatIntervals.TypeA

variable {K E : Type*} [Field K] [Algebra ℂ K] [Field E] [Algebra K E] [Algebra ℂ E]
  [IsScalarTower ℂ K E]
variable {ν : AddValuation K (WithTop ℝ)}
variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {ω : LowerPos n → Fin b → ℚ} {δ : ℝ}
variable {L : Label n (numParams a a' z)} {T : Matrix (Fin n) (Fin n) K}

local notation "σ" => Fin (numParams a a' z)

/-- Multiply each variable by its scaling parameter after passing to an extension field. -/
noncomputable def scaledParams {ι : Type*} (q : ι → K) (r : ι → E) : ι → E :=
  fun i => algebraMap K E (q i) * r i

/-- Evaluate an integral-coefficient polynomial with inputs in an extension field. -/
noncomputable def evalIntegral {ι : Type*} (r : ι → E) :
    MvPolynomial ι (valInt ν) →+* E :=
  eval₂Hom ((algebraMap K E).comp (valInt ν).subtype) r

namespace RealLabelEquations

variable {q : Fin (numParams a a' z) → K} {hv : ComplexResidue ν}
variable (B : RealLabelEquations (a := a) (a' := a') (z := z) hv δ ω L T q)

/-- Rescaling restores the Cramer numerator's contribution to the chart equation. -/
theorem term_mul_evalFactor (r : σ → E) (e : LowerPos n) (f : AllowedPos z) :
    evalIntegral r (B.term e f) * algebraMap K E (B.denominator.factor * T e.row e.col) =
      aeval (scaledParams q r) (cramerNum a a' z L e f) *
        algebraMap K E (T (anchorRows z L f).row (anchorRows z L f).col) := by
  classical
  by_cases hp : cramerNum a a' z L e f ≠ 0
  · have hNZ : algebraMap K E (B.denominator.factor * T e.row e.col) ≠ 0 :=
      (map_ne_zero (algebraMap K E)).2 (mul_ne_zero B.denominator.factor_ne (B.target_ne_zero e))
    rw [term, dite_eq_left hp, map_mul, evalIntegral, eval₂Hom_C]
    unfold scaledParams
    rw [(B.numerator e f hp).eval_eq]
    change algebraMap K E (B.ratio e f hp) * _ * _ = _
    rw [ratio, map_div₀, map_mul]
    field_simp [hNZ]
    rfl
  · rw [term, dite_eq_right hp, map_zero, zero_mul, not_ne_iff.mp hp, map_zero, zero_mul]

/-- A normalized equation vanishes exactly when the corresponding chart equation holds. -/
theorem equation_zero_iff (r : σ → E) (e : LowerPos n) :
    evalIntegral r (B.equation e) = 0 ↔
      LabelEquation a a' z L (T.map (algebraMap K E)) (scaledParams q r) e := by
  classical
  let s := algebraMap K E (B.denominator.factor * T e.row e.col)
  have hs : s ≠ 0 :=
    (map_ne_zero (algebraMap K E)).2 (mul_ne_zero B.denominator.factor_ne (B.target_ne_zero e))
  have hscaled : evalIntegral r (B.equation e) * s =
      aeval (scaledParams q r) (anchorDet a a' z L) * algebraMap K E (T e.row e.col) -
        ∑ f, aeval (scaledParams q r) (cramerNum a a' z L e f) *
          algebraMap K E (T (anchorRows z L f).row (anchorRows z L f).col) := by
    rw [equation, map_sub, map_sum, sub_mul, sum_mul]
    have hsum := Finset.sum_congr rfl (fun f (_ : f ∈ (univ : Finset (AllowedPos z))) =>
      B.term_mul_evalFactor r e f)
    rw [hsum]
    unfold scaledParams
    rw [B.denominator.eval_eq]
    dsimp only [s]
    rw [map_mul]
    change eval₂ ((algebraMap K E).comp (valInt ν).subtype) r B.denominator.normalized *
      (algebraMap K E B.denominator.factor * _) - _ = _
    ring
  calc
    evalIntegral r (B.equation e) = 0 ↔ evalIntegral r (B.equation e) * s = 0 := by
      simp only [mul_eq_zero, hs, or_false]
    _ ↔ _ := by rw [hscaled, sub_eq_zero]; rfl

/-- The square normalized system indexed by the nonanchors. -/
noncomputable def system (k : σ) : MvPolynomial σ (valInt ν) :=
  B.equation (L.nonAnchorAt B.isLabel.card_nonAnchor k)

/-- When the parameters and denominator stay nonzero, the normalized square system and
the chart equations have the same solutions. -/
theorem chartSolution_iff_system
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    (hT : ∀ i j, i < j → T i j = 0) (hTd : ∀ i, T i i ≠ 0)
    (hq : ∀ i, q i ≠ 0) (r : σ → E) (hr : ∀ i, r i ≠ 0)
    (hD : evalIntegral r B.denominator.normalized ≠ 0) :
    ChartSolution a a' z (T.map (algebraMap K E)) (scaledParams q r) ↔
      ∀ k, evalIntegral r (B.system k) = 0 := by
  have hq' (i : σ) : scaledParams q r i ≠ 0 :=
    mul_ne_zero ((map_ne_zero (algebraMap K E)).2 (hq i)) (hr i)
  have hD' : aeval (scaledParams q r) (anchorDet a a' z L) ≠ 0 := by
    unfold scaledParams
    rw [B.denominator.eval_eq]
    exact mul_ne_zero ((map_ne_zero (algebraMap K E)).2 B.denominator.factor_ne) hD
  rw [chartSolution_iff_equations hz hz'
    (fun i j hij => by simp [hT i j hij])
    (fun i => (map_ne_zero (algebraMap K E)).2 (hTd i)) L hq' hD']
  constructor
  · intro h k
    exact (B.equation_zero_iff r _).mpr (h _)
  · intro h e
    by_cases he : L.anchor e = e
    · have hj : anchorRows z L (labelCol B.isLabel e) = e :=
        (anchorRows_labelCol B.isLabel e).trans he
      simpa only [hj] using labelEquation_anchor L (T.map (algebraMap K E))
        (scaledParams q r) (labelCol B.isLabel e)
    · obtain ⟨k, rfl⟩ := L.exists_nonAnchorAt B.isLabel.card_nonAnchor he
      exact (B.equation_zero_iff r _).mp (h k)

/-- The binomials have exponent matrix exactly the exponent matrix of the label. -/
theorem system_reduction (hA : IsConsistent a a' z ω L) (hω : LinearIndependent ℚ ω) :
    (∀ k, (B.system k).map hv.residue =
      torusPoly 1 (B.anchorCoefficient (L.nonAnchorAt B.isLabel.card_nonAnchor k))
        (liftβ ω L k) (liftγ ω B.isLabel k)) ∧
      torusExp (liftβ ω L) (liftγ ω B.isLabel) = L.exponentMatrix :=
  ⟨fun k => B.equation_reduction (L.nonAnchorAt B.isLabel.card_nonAnchor k),
    torusExp_eq_exponentMatrix B.isLabel hA hω⟩

end RealLabelEquations

end Counting
