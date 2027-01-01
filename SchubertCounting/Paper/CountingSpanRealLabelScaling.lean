module

public import SchubertCounting.Paper.CountingSpanRealLabels
public import SchubertCounting.Paper.CountingSpanScaledPolynomial

/-! # Scaled forms of the denominator and Cramer numerators -/

@[expose] public section

namespace Counting

open MvPolynomial Finset

variable {K : Type*} [Field K] [Algebra ℂ K] {ν : AddValuation K (WithTop ℝ)}
variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)}
variable {ω : LowerPos n → Fin b → ℚ} {δ : ℝ}
variable {L : Label n (numParams a a' z)}

local notation "σ" => Fin (numParams a a' z)

/-- The scaled forms of the denominator and all nonzero Cramer numerators at a label. -/
structure RealLabelScaling (hv : ComplexResidue ν) (δ : ℝ) (ω : LowerPos n → Fin b → ℚ)
    (L : Label n (numParams a a' z)) (q : σ → K) where
  /-- The denominator normalized by its least term. -/
  denominator : ScaledPolyForm hv (anchorDet a a' z L) q (lowExp (L.values ω) (anchorDet a a' z L))
  /-- A nonzero numerator normalized by its least term. -/
  numerator (e : LowerPos n) (f : AllowedPos z) (_ : cramerNum a a' z L e f ≠ 0) :
    ScaledPolyForm hv (cramerNum a a' z L e f) q (lowExp (L.values ω) (cramerNum a a' z L e f))
  /-- The dividing scalar has the predicted denominator value. -/
  denominator_value : val0 ν denominator.factor =
    realLabelPolyValue δ (L.values ω) (anchorDet a a' z L)
  /-- The dividing scalar has the predicted numerator value. -/
  numerator_value (e : LowerPos n) (f : AllowedPos z) (hN : cramerNum a a' z L e f ≠ 0) :
    val0 ν (numerator e f hN).factor = realLabelPolyValue δ (L.values ω) (cramerNum a a' z L e f)

/-- Preserving the finite comparisons makes every chosen least term strictly minimal. -/
theorem exists_realLabelScaling (hv : ComplexResidue ν) (hL : L.IsLabel z)
    (hω : LinearIndependent ℚ ω) (hD : anchorDet a a' z L ≠ 0) {q : σ → K}
    (hq : ∀ i, q i ≠ 0) (hval : ∀ i, val0 ν (q i) = realPriority δ b (L.values ω i))
    (hcompare : ∀ p ∈ labelTestPolynomials a a' z L, ∀ m ∈ p.support,
      toLex (polyVec (L.values ω) p) < toLex (expVal (L.values ω) m) →
        realPriority δ b (polyVec (L.values ω) p) < realPriority δ b (expVal (L.values ω) m)) :
    Nonempty (RealLabelScaling (a := a) (a' := a') (z := z) hv δ ω L q) := by
  classical
  let W := L.values ω
  let φ := realPriority δ b
  have hW : LinearIndependent ℚ W := Label.linearIndependent_values hL hω
  have hTerm (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) (hm : m ∈ p.support) :
      val0 ν (scaledTerm q p m) = φ (expVal W m) := by
    rw [val0_scaledTerm hv hq hm, expVal, map_sum]
    exact sum_congr rfl fun i _ => by rw [hval, Nat.cast_smul_eq_nsmul, map_nsmul]
  have hForm (p : MvPolynomial σ ℂ) (hp : p ∈ labelTestPolynomials a a' z L) (hp0 : p ≠ 0) :
      ∃ A : ScaledPolyForm hv p q (lowExp W p),
        val0 ν A.factor = realLabelPolyValue δ W p := by
    have hm := lowExp_mem W hp0
    obtain ⟨A⟩ := exists_scaledPolyForm hv p hq hm (fun i hi hne => by
      rw [hTerm p _ hm, hTerm p i hi, expVal_lowExp W hp0]
      exact hcompare p hp i hi (polyVec_lt_expVal hW hi hne))
    exact ⟨A, by
      rw [A.factor_eq, hTerm p _ hm, expVal_lowExp W hp0,
        realLabelPolyValue_eq δ W p (hcompare p hp)]⟩
  obtain ⟨D, hDv⟩ := hForm _ (mem_insert_self _ _) hD
  have hN (e : LowerPos n) (f : AllowedPos z) (hNZ : cramerNum a a' z L e f ≠ 0) :
      ∃ A : ScaledPolyForm hv (cramerNum a a' z L e f) q
        (lowExp W (cramerNum a a' z L e f)),
        val0 ν A.factor = realLabelPolyValue δ W (cramerNum a a' z L e f) :=
    hForm _ (mem_insert_of_mem (mem_image.mpr ⟨(e, f), mem_univ _, rfl⟩)) hNZ
  exact ⟨⟨D, fun e f hNZ => Classical.choose (hN e f hNZ), hDv,
    fun e f hNZ => Classical.choose_spec (hN e f hNZ)⟩⟩

end Counting
