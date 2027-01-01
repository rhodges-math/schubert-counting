module

public import SchubertCounting.Paper.CountingPerturbCenterFamily
public import SchubertCounting.Paper.CountingPerturbThirdFlagTau

/-! # The family `g(b)` as a perturbation by polynomial blocks

Since the label is consistent, dividing each lower block of `g(b)` by the corresponding scalar
entry of `g` gives an integral polynomial with constant term `I_h`. The relative blocks `famRel`
of the family `g(b) = ∑_j L_j ⊗ (I_h + b_j)` are power series; here they are written as
polynomials `famPoly` (`coeBlk_famPoly`), so that the results stated for polynomial perturbations
apply to the family: its Gauss values are nonnegative (`famPoly_gaussVal_nonneg`), its
constant term is `I_h` (`famPoly_const`), and `g(b) = pertTarget g (coeBlk famPoly)`
(`famTarget_eq_pertTarget_poly`).
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux Matrix MvPowerSeries

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {h : ℕ}

section Defs

variable {K : Type*} [Field K] [Algebra ℂ K]

variable (z h K) in
/-- The `h × h` matrix `b_j` of polynomial indeterminates of the anchor matched with `f`. -/
noncomputable def bPoly (f : AllowedPos z) :
    Matrix (Fin h) (Fin h) (MvPolynomial (AllowedPos z × Fin h × Fin h) K) :=
  fun r c => MvPolynomial.X (f, r, c)

variable (a a' z h) in
/-- The relative blocks `g_e⁻¹ g(b)_e` of the family `g(b)` as polynomials (and `I_h` above the
diagonal). -/
noncomputable def famPoly (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (r c : Fin n) :
    Matrix (Fin h) (Fin h) (MvPolynomial (AllowedPos z × Fin h × Fin h) K) :=
  if hrc : c ≤ r then
    ∑ f, (MvPolynomial.C ((centerTarget a a' z L q t r c)⁻¹ *
      (graphEntry a a' z L q (LowerPos.mk r c hrc) f * t f)) :
        MvPolynomial (AllowedPos z × Fin h × Fin h) K) • (1 + bPoly z h K f)
  else 1

/-- **The relative blocks of the family `g(b)` are polynomial blocks.** -/
theorem coeBlk_famPoly (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) : coeBlk (famPoly a a' z h L q t) = famRel a a' z h L q t := by
  refine funext fun r => funext fun c => Matrix.ext fun i j => ?_
  simp only [coeBlk, Matrix.map_apply, famPoly, famRel]
  split_ifs with hrc
  · rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.one_apply, map_sum, map_mul, map_add, bPoly, bVar]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · simp only [Matrix.one_apply]
    split_ifs <;> simp

/-- **`g(b)` is the perturbation of `g` by the polynomial blocks `famPoly`.** -/
theorem famTarget_eq_pertTarget_poly (L : Label n (numParams a a' z))
    {q : Fin (numParams a a' z) → K} {t : AllowedPos z → K}
    (hg : ∀ e : LowerPos n, centerEntry a a' z L q t e ≠ 0) :
    famTarget a a' z h L q t =
      pertTarget (centerTarget a a' z L q t) (coeBlk (famPoly a a' z h L q t)) := by
  rw [coeBlk_famPoly]
  exact famTarget_eq_pertTarget L hg

end Defs

section Valued

variable {ω : LowerPos n → Fin b → ℚ} {L : Label n (numParams a a' z)}
variable {q : Fin (numParams a a' z) → IterPuiseux b} {t : AllowedPos z → IterPuiseux b}
variable (hL : L.IsLabel z) (hω : LinearIndependent ℚ ω) (hC : IsConsistent a a' z ω L)
  (hc : IsCenter ω L q t)
include hL hω hC hc

/-- **The relative polynomial blocks of the family `g(b)` are Gauss integral.** -/
theorem famPoly_gaussVal_nonneg (r c : Fin n) (i j : Fin h) :
    0 ≤ gaussVal (val b) (famPoly a a' z h L q t r c i j) := by
  rw [← coe_mem_intSeries_iff]
  have e : ((famPoly a a' z h L q t r c i j : MvPolynomial _ _) :
      MvPowerSeries (AllowedPos z × Fin h × Fin h) (IterPuiseux b)) =
      famRel a a' z h L q t r c i j := by
    rw [← coeBlk_famPoly]
    rfl
  rw [e]
  exact famRel_mem_intSeries hL hω hC hc r c i j

/-- **The relative polynomial blocks of the family `g(b)` have constant term `I_h`.** -/
theorem famPoly_const (r c : Fin n) :
    (famPoly a a' z h L q t r c).map (fun p => p.coeff 0) = 1 := by
  have e := famRel_const (h := h) hL hω hC hc r c
  rw [← coeBlk_famPoly] at e
  ext i j
  have := congrFun (congrFun e i) j
  simpa only [coeBlk, Matrix.map_apply, constCoeff_coe_poly] using this

/-- `g(b)` is the polynomial perturbation of the center (at a center). -/
theorem famTarget_eq_pertTarget_center :
    famTarget a a' z h L q t =
      pertTarget (centerTarget a a' z L q t) (coeBlk (famPoly a a' z h L q t)) :=
  famTarget_eq_pertTarget_poly L fun e => (centerEntry_valued hL hω hC hc e).1

variable (hM : IsStrictMonge ω)
include hM

end Valued

end Counting
