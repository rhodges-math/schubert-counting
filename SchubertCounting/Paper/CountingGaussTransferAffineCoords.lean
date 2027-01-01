module

public import SchubertCounting.Paper.CountingGaussTransferFraction
public import SchubertCounting.Paper.CountingGaussTransferMin
public import SchubertCounting.Paper.CountingSpanValue

/-!
# A common auxiliary cost for many central coordinates

All increment coordinates in the split cyclic calculation receive the same
varying cost. The Gauss value of any rational entry is a difference of finite
affine minima, using the combined increment degree as the slope.
-/

@[expose] public section

namespace Counting

open MvPolynomial Set GaussCostTerm
open WithTop.LinearOrderedAddCommGroup

variable {K σ : Type*} [Field K] [Fintype σ]

/-- A fixed monomial weight plus its degree in the auxiliary variables
times their common changing cost. -/
noncomputable def affineMonomialWeight (w : (σ →₀ ℕ) →+ ℝ) (s : (σ →₀ ℕ) →+ ℚ)
    (h : ℝ) : (σ →₀ ℕ) →+ ℝ where
  toFun m := s m • h + w m
  map_zero' := by simp
  map_add' m n := by
    rw [map_add, map_add, add_smul]
    abel

/-- The term's fixed coefficient value and its two monomial costs. -/
noncomputable def affineGaussTerm (ν : AddValuation K (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (s : (σ →₀ ℕ) →+ ℚ) (p : MvPolynomial σ K)
    (m : p.support) : GaussCostTerm :=
  ⟨val0 ν (p.coeff m.1) + w m.1, s m.1⟩

omit [Fintype σ] in
/-- The weighted term value is the value of its corresponding affine term. -/
theorem weightedTerm_eq_affineGaussTerm (ν : AddValuation K (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (s : (σ →₀ ℕ) →+ ℚ) (p : MvPolynomial σ K)
    (h : ℝ) (m : p.support) :
    weightedTerm ν (affineMonomialWeight w s h) p m.1 = ↑((affineGaussTerm ν w s p m).eval h) := by
  rw [weightedTerm, ← coe_val0 ν (mem_support_iff.mp m.2), ← WithTop.coe_add, WithTop.coe_inj]
  change val0 ν (p.coeff m.1) + (s m.1 • h + w m.1) =
    s m.1 • h + (val0 ν (p.coeff m.1) + w m.1)
  abel

omit [Fintype σ] in
/-- At each common auxiliary cost the polynomial value is the least affine term. -/
theorem weightedGauss_eq_min_affine (ν : AddValuation K (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (s : (σ →₀ ℕ) →+ ℚ) (p : MvPolynomial σ K)
    [Nonempty {m // m ∈ p.support}] (h : ℝ) :
    weightedGauss ν (affineMonomialWeight w s h) p = ↑(minValue (affineGaussTerm ν w s p) h) := by
  obtain ⟨m, hm⟩ := exists_minValue_eq (affineGaussTerm ν w s p) h
  apply le_antisymm
  · rw [hm, ← weightedTerm_eq_affineGaussTerm ν w s p h m]
    exact weightedGauss_le_term _ _ _ _
  · rw [weightedGauss, Finset.le_inf_iff]
    intro j hj
    rw [weightedTerm_eq_affineGaussTerm ν w s p h ⟨j, hj⟩, WithTop.coe_le_coe]
    exact minValue_le (affineGaussTerm ν w s p) h ⟨j, hj⟩

/-- A fraction of nonzero polynomials has a value given by the difference of
the two affine minima. -/
theorem val0_weightedGaussFrac_affine (ν : AddValuation K (WithTop ℝ))
    (w : (σ →₀ ℕ) →+ ℝ) (s : (σ →₀ ℕ) →+ ℚ) (p : MvPolynomial σ K)
    (q : nonZeroDivisors (MvPolynomial σ K)) [Nonempty {m // m ∈ p.support}]
    [Nonempty {m // m ∈ (q : MvPolynomial σ K).support}] (h : ℝ) :
    val0 (weightedGaussFrac ν (affineMonomialWeight w s h))
      (IsLocalization.mk' (FractionRing (MvPolynomial σ K)) p q) =
      minValue (affineGaussTerm ν w s p) h - minValue (affineGaussTerm ν w s q.1) h := by
  rw [val0, weightedGaussFrac_mk', weightedGauss_eq_min_affine, weightedGauss_eq_min_affine,
    ← coe_sub, WithTop.untopD_coe]

variable {r : Type*} [Fintype r]

end Counting
