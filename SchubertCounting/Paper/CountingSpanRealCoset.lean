module

public import SchubertCounting.Paper.CountingSpanRealLowest
public import SchubertCounting.Paper.CountingFormulaCoset

/-! # Cramer minima in the real-valued chart
-/

@[expose] public section

namespace Counting

open MvPolynomial Matrix

variable {K : Type*} [Field K] [Algebra ℂ K]
variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}

local notation "σ" => Fin (numParams a a' z)

/-- A pair of flags in the two charts, with independent real parameter values. -/
structure RealValuedSolution (ν : AddValuation K (WithTop ℝ)) (ω : LowerPos n → ℝ) where
  /-- The target matrix. -/
  T : Matrix (Fin n) (Fin n) K
  /-- The parameters of both charts. -/
  q : σ → K
  /-- The coordinates of the matrix with allowed support. -/
  s : AllowedPos z → K
  /-- The coefficient field is the residue field of the real valuation. -/
  residue : ComplexResidue ν
  /-- The lower target entries are nonzero. -/
  T_ne (e : LowerPos n) : T e.row e.col ≠ 0
  /-- The lower target entries have the given values. -/
  value_T (e : LowerPos n) : val0 ν (T e.row e.col) = ω e
  /-- The chart parameters are nonzero. -/
  q_ne (i : σ) : q i ≠ 0
  /-- The values of the chart parameters are independent over the rationals. -/
  indep : LinearIndependent ℚ fun i => val0 ν (q i)
  /-- The incidence equations before eliminating the coordinates of the supported matrix. -/
  eq_mulVec (e : LowerPos n) : T e.row e.col = (paramMatrix a a' z q *ᵥ s) e

namespace RealValuedSolution

variable {ν : AddValuation K (WithTop ℝ)} {ω : LowerPos n → ℝ}
variable (S : RealValuedSolution (a := a) (a' := a') (z := z) ν ω)

/-- The values of the chart parameters. -/
noncomputable def W : σ → ℝ := fun i => val0 ν (S.q i)

/-- Two target entries lie in one coset when their value difference is in the parameter span. -/
def SameCoset (e f : LowerPos n) : Prop :=
  ω e - ω f ∈ Submodule.span ℚ (Set.range S.W)

/-- Incidence coefficients are evaluations of their formal polynomials. -/
theorem paramMatrix_apply (e : LowerPos n) (f : AllowedPos z) :
    paramMatrix a a' z S.q e f = aeval S.q (formalMatrix a a' z e f) := by
  rw [← formalMatrix_map_aeval]
  rfl

/-- A nonzero coefficient times a target entry has the sum of the two values. -/
theorem term_value {c : MvPolynomial σ ℂ} (hc : c ≠ 0) (e : LowerPos n) :
    aeval S.q c * S.T e.row e.col ≠ 0 ∧
      val0 ν (aeval S.q c * S.T e.row e.col) = realPolyValue S.W c + ω e := by
  obtain ⟨hn, hv⟩ := aeval_realPolyValue S.residue S.q_ne S.indep hc
  exact ⟨mul_ne_zero hn (S.T_ne e), by rw [val0_mul ν hn (S.T_ne e), hv, S.value_T]; rfl⟩

/-- A term of Cramer's rule vanishes exactly when its coefficient polynomial does. -/
theorem term_ne_zero_iff (c : MvPolynomial σ ℂ) (e : LowerPos n) :
    aeval S.q c * S.T e.row e.col ≠ 0 ↔ c ≠ 0 :=
  ⟨fun h hc => h (by rw [hc, map_zero, zero_mul]), fun hc => (S.term_value hc e).1⟩

/-- Along distinct cosets one term is uniquely lowest in every nonzero row combination. -/
theorem sum_lowest {ι : Type*} [Fintype ι] (rows : ι → LowerPos n)
    (hrows : ∀ i j, S.SameCoset (rows i) (rows j) → i = j)
    (c : ι → MvPolynomial σ ℂ) (hc : ∃ i, c i ≠ 0) :
    ∃ i₀, c i₀ ≠ 0 ∧ ∑ i, aeval S.q (c i) * S.T (rows i).row (rows i).col ≠ 0 ∧
      val0 ν (∑ i, aeval S.q (c i) * S.T (rows i).row (rows i).col) =
        realPolyValue S.W (c i₀) + ω (rows i₀) ∧
      ∀ i, i ≠ i₀ → c i ≠ 0 → realPolyValue S.W (c i₀) + ω (rows i₀) <
        realPolyValue S.W (c i) + ω (rows i) := by
  classical
  let f i := aeval S.q (c i) * S.T (rows i).row (rows i).col
  have hNz : ∃ i ∈ (Finset.univ : Finset ι), f i ≠ 0 := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, Finset.mem_univ _, (S.term_ne_zero_iff _ _).mpr hi⟩
  have hinj (i j : ι) (hi : f i ≠ 0) (hj : f j ≠ 0) (he : ν (f i) = ν (f j)) : i = j := by
    have hc_i := (S.term_ne_zero_iff (c i) (rows i)).mp hi
    have hc_j := (S.term_ne_zero_iff (c j) (rows j)).mp hj
    have hv : realPolyValue S.W (c i) + ω (rows i) = realPolyValue S.W (c j) + ω (rows j) :=
      ((S.term_value hc_i _).2.symm.trans (congrArg (WithTop.untopD 0) he)).trans
        (S.term_value hc_j _).2
    apply hrows
    change ω (rows i) - ω (rows j) ∈ _
    rw [show ω (rows i) - ω (rows j) =
      realPolyValue S.W (c j) - realPolyValue S.W (c i) by linarith]
    exact Submodule.sub_mem _ (genericMonomialWeight_mem_span _ _)
      (genericMonomialWeight_mem_span _ _)
  obtain ⟨i₀, -, hi₀, he, hLt⟩ :=
    exists_value_sum_minimum (ν := ν) f hNz (fun i _ j _ => hinj i j)
  have hSum := ν.ne_top_iff.mp (he.trans_ne (ν.ne_top_iff.mpr hi₀))
  have hc₀ := (S.term_ne_zero_iff (c i₀) (rows i₀)).mp hi₀
  refine ⟨i₀, hc₀, hSum, (congrArg (WithTop.untopD 0) he).trans (S.term_value hc₀ _).2,
    fun i hi hci => ?_⟩
  have h := hLt i (Finset.mem_univ _) hi
  rw [← coe_val0 ν hi₀, ← coe_val0 ν ((S.term_ne_zero_iff (c i) (rows i)).mpr hci),
    WithTop.coe_lt_coe] at h
  exact (S.term_value hc₀ _).2 ▸ (S.term_value hci _).2 ▸ h

/-- `∑_f c_f(q) g_{I f} = ∑_g ((c M_I)_g)(q) s_g`, by (2.10). -/
theorem sum_rows_eq (rows : AllowedPos z → LowerPos n)
    (c : AllowedPos z → MvPolynomial (Fin (numParams a a' z)) ℂ) :
    ∑ f, aeval S.q (c f) * S.T (rows f).row (rows f).col =
      ∑ g, aeval S.q ((c ᵥ* rowsMat a a' z rows) g) * S.s g := by
  simp only [S.eq_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum, vecMul, rowsMat,
    Matrix.submatrix_apply, id, map_sum, map_mul, S.paramMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-- **`M_I` is invertible over `ℂ(q)`** for positions `I` in distinct cosets: a dependence among
its rows would give a vanishing combination `∑ c_f(q) g_{I f}` by (2.10). -/
theorem det_rows_ne_zero (rows : AllowedPos z → LowerPos n)
    (hrows : ∀ f g, S.SameCoset (rows f) (rows g) → f = g) :
    (rowsMat a a' z rows).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  obtain ⟨-, -, hne, -⟩ := S.sum_lowest rows hrows c (Function.ne_iff.1 hc)
  rw [S.sum_rows_eq rows c, hcM] at hne
  simp at hne

/-- **Cramer's rule at the solution**: `g_e det M_I(q) = ∑_f D_{ef}(q) g_{I f}` with
`D = M adj(M_I)`. -/
theorem cramer_eval (rows : AllowedPos z → LowerPos n) (e : LowerPos n) :
    aeval S.q (rowsMat a a' z rows).det * S.T e.row e.col =
      ∑ f, aeval S.q ((formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f) *
        S.T (rows f).row (rows f).col := by
  rw [S.sum_rows_eq rows]
  have hmat : formalMatrix a a' z * adjugate (rowsMat a a' z rows) * rowsMat a a' z rows =
      (rowsMat a a' z rows).det • formalMatrix a a' z := by
    rw [Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have hN : (fun f => (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f) ᵥ*
      rowsMat a a' z rows = (rowsMat a a' z rows).det • formalMatrix a a' z e := by
    funext g
    exact congrFun (congrFun hmat e) g
  rw [hN, S.eq_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, S.paramMatrix_apply, mul_assoc]

/-- **The lowest summand of Cramer's rule**: for positions `I` in distinct cosets,
the sum `∑_f D_{ef}(q) g_{I f}` has a unique summand of lowest value, and its value is that of
`g_e det M_I(q)`. -/
theorem exists_lowest_column (rows : AllowedPos z → LowerPos n)
    (hrows : ∀ f g, S.SameCoset (rows f) (rows g) → f = g) (e : LowerPos n) :
    ∃ f₀, (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f₀ ≠ 0 ∧
      realPolyValue S.W ((formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f₀) +
        ω (rows f₀) =
        realPolyValue S.W (rowsMat a a' z rows).det + ω e ∧
      ∀ f, f ≠ f₀ → (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f ≠ 0 →
        realPolyValue S.W (rowsMat a a' z rows).det + ω e <
          realPolyValue S.W ((formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f) +
          ω (rows f) := by
  have hΔ := S.det_rows_ne_zero rows hrows
  have hL := S.term_value hΔ e
  have hc : ∃ f, (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := S.cramer_eval rows e
    simp only [h, map_zero, zero_mul, Finset.sum_const_zero] at this
    exact hL.1 this
  obtain ⟨f₀, hf₀, -, hv, hlt⟩ := S.sum_lowest rows hrows
    (fun f => (formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f) hc
  have hv' : realPolyValue S.W (rowsMat a a' z rows).det + ω e =
      realPolyValue S.W ((formalMatrix a a' z * adjugate (rowsMat a a' z rows)) e f₀) +
        ω (rows f₀) := by
    rw [← hL.2, S.cramer_eval rows e]
    exact hv
  refine ⟨f₀, hf₀, hv'.symm, fun f hf hcf => ?_⟩
  rw [hv']
  exact hlt f hf hcf


end RealValuedSolution

end Counting
