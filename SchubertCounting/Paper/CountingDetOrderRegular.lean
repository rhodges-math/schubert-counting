module

public import SchubertCounting.Paper.CountingGaussTransferSplitSeries
public import SchubertCounting.Paper.CountingLetterRankFlatRank
public import SchubertCounting.Paper.CountingLetterRankRationalOrder
public import SchubertCounting.Paper.CountingRankOptFormula

/-! # Determinant order under a coefficient matrix representation -/

@[expose] public section

namespace Counting

open SkewFields Matrix GaussSeries

noncomputable section

variable {D E J m n : Type*} [DivisionRing D] [DivisionRing E] [Fintype J] [DecidableEq J]

/-- Apply a matrix representation to the Laurent coefficients and flatten. -/
def laurRegularFlat (φ : D →+* Matrix J J E) (A : Matrix m n (Laur D)) :
    Matrix (m × J) (n × J) (Laur E) :=
  flatMat (A.map (splitSeriesHom φ))

/-- Laurent coefficients are read from the same ground-coefficient block. -/
theorem coeff_laurRegularFlat (φ : D →+* Matrix J J E) (A : Matrix m n (Laur D))
    (p : m × J) (q : n × J) (j : ℤ) :
    coeffL (laurRegularFlat φ A p q) j = φ (coeffL (A p.1 q.1) j) p.2 q.2 :=
  coeff_splitSeriesHom φ (A p.1 q.1) p.2 q.2 (Multiplicative.ofAdd j)

/-- Flattening the coefficient representation preserves products. -/
theorem laurRegularFlat_mul {p : Type*} [Fintype n] (φ : D →+* Matrix J J E)
    (A : Matrix m n (Laur D)) (B : Matrix n p (Laur D)) :
    laurRegularFlat φ (A * B) = laurRegularFlat φ A * laurRegularFlat φ B := by
  simp only [laurRegularFlat, Matrix.map_mul, flatMatBlk_mul]

/-- Flattening the coefficient representation preserves identities. -/
theorem laurRegularFlat_one [DecidableEq n] (φ : D →+* Matrix J J E) :
    laurRegularFlat φ (1 : Matrix n n (Laur D)) = 1 := by
  let ψ : Laur D →+* Matrix J J (Laur E) := splitSeriesHom φ
  change flatMat ((1 : Matrix n n (Laur D)).map ψ) = 1
  rw [Matrix.map_one ψ (map_zero ψ) (map_one ψ), flatMatBlk_one]

/-- Applying the representation to an integral matrix leaves every entry integral. -/
theorem laurRegularFlat_isIntMat (φ : D →+* Matrix J J E) {A : Matrix m n (Laur D)}
    (hA : IsIntMat A) : IsIntMat (laurRegularFlat φ A) := by
  intro p q j hj
  rw [coeff_laurRegularFlat, hA p.1 q.1 j hj, map_zero, Matrix.zero_apply]

/-- Integral changes of basis stay integral with an integral inverse. -/
theorem laurRegularFlat_isIntUnit [Fintype n] [DecidableEq n] (φ : D →+* Matrix J J E)
    {A : Matrix n n (Laur D)} (hA : IsIntUnit A) : IsIntUnit (laurRegularFlat φ A) := by
  obtain ⟨hA, B, hB, h₁, h₂⟩ := hA
  refine ⟨laurRegularFlat_isIntMat φ hA, laurRegularFlat φ B, laurRegularFlat_isIntMat φ hB, ?_, ?_⟩
  · rw [← laurRegularFlat_mul, h₁, laurRegularFlat_one]
  · rw [← laurRegularFlat_mul, h₂, laurRegularFlat_one]

/-- A central power of the Laurent variable acts by the same power on every copy. -/
theorem splitSeriesHom_piPow (φ : D →+* Matrix J J E) (j : ℤ) :
    splitSeriesHom φ (piPow j : Laur D) = diagonal (fun _ : J => (piPow j : Laur E)) := by
  refine Matrix.ext fun p q => laur_ext fun i => ?_
  change φ (coeffL (piPow j : Laur D) i) p q = _
  by_cases hpq : p = q <;> by_cases hij : i = j <;>
    simp [coeffL_piPow, hpq, hij, coeffL_zero]

private theorem laurRegularFlat_diagonal [DecidableEq n] (φ : D →+* Matrix J J E) (μ : n → ℤ) :
    laurRegularFlat φ (diagonal fun i => piPow (μ i)) =
      diagonal (fun p : n × J => piPow (μ p.1)) := by
  refine Matrix.ext fun p q => ?_
  change splitSeriesHom φ ((diagonal fun i => piPow (μ i)) p.1 q.1) p.2 q.2 = _
  by_cases hp : p.1 = q.1 <;> by_cases hq : p.2 = q.2 <;>
    simp [Matrix.diagonal_apply, hp, hq, Prod.ext_iff, splitSeriesHom_piPow]

/-- The represented and flattened matrix multiplies its Laurent determinant order by the
number of copies. Singularity is preserved when the representation has positive size. -/
theorem detOrder_laurRegularFlat [Fintype n] [DecidableEq n] [Nonempty J]
    (φ : D →+* Matrix J J E) (A : Matrix n n (Laur D)) :
    detOrder (laurRegularFlat φ A) = scaleDetOrder (Fintype.card J) (detOrder A) := by
  by_cases hu : IsUnit A
  · obtain ⟨v, hv⟩ := exists_isOrdDet hu
    rw [detOrder_eq_finite hv]
    change detOrder (laurRegularFlat φ A) = ↑((Fintype.card J : ℤ) * v)
    apply detOrder_eq_finite
    obtain ⟨P, Q, μ, hp, hq, hA, hμ⟩ := hv
    refine ⟨laurRegularFlat φ P, laurRegularFlat φ Q, fun p => μ p.1,
      laurRegularFlat_isIntUnit φ hp, laurRegularFlat_isIntUnit φ hq, ?_, ?_⟩
    · rw [hA, laurRegularFlat_mul, laurRegularFlat_mul, laurRegularFlat_diagonal]
    · calc
        _ = ∑ i : n, (Fintype.card J : ℤ) * μ i := by simp [Fintype.sum_prod_type]
        _ = _ := by rw [← Finset.mul_sum, hμ]
  · rw [detOrder_eq_top_iff.mpr hu]
    change detOrder (laurRegularFlat φ A) = ⊤
    apply detOrder_eq_top_iff.mpr
    intro h
    apply hu
    apply isUnit_of_rightRank_eq
    refine (rightRank_le_card _).antisymm
        (Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := J)))
    have hR := card_le_rightRank_of_ker _ ((isUnit_iff_mulVec_eq_zero _).mp h)
    rw [Fintype.card_prod, laurRegularFlat, rightRank_flatMat_map_eq] at hR
    exact hR

end

end Counting
