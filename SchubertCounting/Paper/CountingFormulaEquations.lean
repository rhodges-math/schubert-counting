module

public import SchubertCounting.Paper.CountingFormulaUnique

/-!
# The equations of a label (proof of Theorem 1.5)

Fix a label with anchors `J` and `det M_J ≠ 0`. At nonzero parameters `q` with
`det M_J(q) ≠ 0`, a chart solution is exactly a solution of the `ℓ(w)` remaining equations
`g_e det M_J(q) = ∑_f D_{ef}(q) g_{j_f}` (`e ∉ J`): "the anchor equations now determine `S`
uniquely". The equations at the anchors hold identically, since the anchor rows of `G` form the
identity.
* `cramer_of_mulVec`: `g_e = (M(q) s)_e` implies the equations;
* `chartSolution_iff_equations`: the equivalence.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux Matrix

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {K : Type*} [Field K] [Algebra ℂ K]

/-- The equation of the label at the position `e`: `g_e det M_J(q) = ∑_f D_{ef}(q) g_{j_f}`. -/
def LabelEquation (a a' z : Equiv.Perm (Fin n)) (L : Label n (numParams a a' z))
    (T : Matrix (Fin n) (Fin n) K) (q : Fin (numParams a a' z) → K) (e : LowerPos n) : Prop :=
  MvPolynomial.aeval q (anchorDet a a' z L) * T e.row e.col =
    ∑ f, MvPolynomial.aeval q (cramerNum a a' z L e f) *
      T (anchorRows z L f).row (anchorRows z L f).col

/-- The entries of `D(q)`: `D(q)_{ef} = ∑_g M(q)_{eg} adj(M_J)(q)_{gf}`. -/
theorem aeval_cramerNum (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (e : LowerPos n) (f : AllowedPos z) :
    MvPolynomial.aeval q (cramerNum a a' z L e f) = ∑ g, paramMatrix a a' z q e g *
      MvPolynomial.aeval q (adjugate (anchorMat a a' z L) g f) := by
  rw [cramerNum, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul, ← formalMatrix_map_aeval]
  rfl

/-- **Cramer's rule at a point**: `g_e = (M(q) s)_e` at every position gives the equation of the
label at every position. -/
theorem cramer_of_mulVec (L : Label n (numParams a a' z)) {T : Matrix (Fin n) (Fin n) K}
    {q : Fin (numParams a a' z) → K} {s : AllowedPos z → K}
    (hs : ∀ e : LowerPos n, T e.row e.col = (paramMatrix a a' z q *ᵥ s) e) (e : LowerPos n) :
    LabelEquation a a' z L T q e := by
  have hmat := congrFun (congrFun (cramerNum_mul_anchorMat a a' z L) e)
  have hg : ∀ g, ∑ f, MvPolynomial.aeval q (cramerNum a a' z L e f) *
      paramMatrix a a' z q (anchorRows z L f) g =
      MvPolynomial.aeval q (anchorDet a a' z L) * paramMatrix a a' z q e g := by
    intro g
    have := congrArg (MvPolynomial.aeval q) (hmat g)
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at this
    rw [← formalMatrix_map_aeval]
    simpa only [anchorMat, Matrix.submatrix_apply, id, Matrix.map_apply] using this
  simp only [LabelEquation, hs, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_assoc, ← hg g, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-- The equations at the anchors hold identically: the anchor rows of `G` form the identity. -/
theorem labelEquation_anchor (L : Label n (numParams a a' z)) (T : Matrix (Fin n) (Fin n) K)
    (q : Fin (numParams a a' z) → K) (f' : AllowedPos z) :
    LabelEquation a a' z L T q (anchorRows z L f') := by
  simp only [LabelEquation, cramerNum_anchorRows, apply_ite (MvPolynomial.aeval q), map_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The chart solutions are the solutions of the equations of the label**: at
nonzero parameters with `det M_J(q) ≠ 0`, for `g` lower triangular with nonzero diagonal. -/
theorem chartSolution_iff_equations
    (hz : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (BruhatIntervals.TypeA.permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) K} (hT : ∀ r c, r < c → T r c = 0) (hTd : ∀ k, T k k ≠ 0)
    (L : Label n (numParams a a' z)) {q : Fin (numParams a a' z) → K} (hq : ∀ i, q i ≠ 0)
    (hΔ : MvPolynomial.aeval q (anchorDet a a' z L) ≠ 0) :
    ChartSolution a a' z T q ↔ ∀ e, LabelEquation a a' z L T q e := by
  rw [chartSolution_iff hz hz' hT hTd]
  constructor
  · rintro ⟨-, s, hs⟩
    exact cramer_of_mulVec L hs
  · intro heq
    refine ⟨hq, fun g => (MvPolynomial.aeval q (anchorDet a a' z L))⁻¹ *
      ∑ f, MvPolynomial.aeval q (adjugate (anchorMat a a' z L) g f) *
        T (anchorRows z L f).row (anchorRows z L f).col, fun e => ?_⟩
    have h := heq e
    simp only [LabelEquation, aeval_cramerNum, Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    calc T e.row e.col = (MvPolynomial.aeval q (anchorDet a a' z L))⁻¹ *
          (MvPolynomial.aeval q (anchorDet a a' z L) * T e.row e.col) := by
          rw [← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
      _ = _ := by
          rw [h]
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
          ring

end Counting
