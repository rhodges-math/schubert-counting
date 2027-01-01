module

public import SchubertCounting.Paper.CountingDifferentialRows

/-!
# The infinitesimal diagonal action (the differential identity)

For block diagonal `L = diag(l)`, `R = diag(r)`, replacing `g` by `L g R⁻¹` carries `F, G, H` to
`L F, R G, L H` and `U` to `L U L⁻¹`. Infinitesimally, the target variation `l g - g r` has the list
`Γ(l, r)` as its right logarithmic variations: `linTangent_gam` checks the linearized system for it,
so `D (l g - g r) = Γ(l, r)` by uniqueness.
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The infinitesimal diagonal action `Γ(l, r)` at a point. -/
noncomputable def ChartPoint.gam (p : ChartPoint R n h a a' z)
    (l r : Fin n → Matrix (Fin h) (Fin h) R) : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R :=
  diagAct p.rows (Sum.elim l r)

/-- The `x`-part of `Γ(l, r)` is the row direction of the chart of `F` at `l`. -/
theorem ChartPoint.outX_gam (p : ChartPoint R n h a a' z)
    (l r : Fin n → Matrix (Fin h) (Fin h) R) : outX (p.gam l r) = rowDir p.rowsX l := by
  funext k
  unfold outX
  rw [rowDir_apply]
  by_cases hk : k < paramCount a z
  · have hk' : k < p.rowsX.length := by rw [p.rowsX_length]; exact hk
    simp only [hk, hk', ↓reduceDIte, ChartPoint.gam, diagAct, p.rows_xIdx]
    rfl
  · have hk' : ¬ k < p.rowsX.length := by rw [p.rowsX_length]; exact hk
    simp only [hk, hk', ↓reduceDIte]

/-- The `y`-part of `Γ(l, r)` is the row direction of the chart of `G` at `r`. -/
theorem ChartPoint.outY_gam (p : ChartPoint R n h a a' z)
    (l r : Fin n → Matrix (Fin h) (Fin h) R) : outY (p.gam l r) = rowDir p.rowsY r := by
  funext k
  unfold outY
  rw [rowDir_apply]
  by_cases hk : k < paramCount a' z
  · have hk' : k < p.rowsY.length := by rw [p.rowsY_length]; exact hk
    simp only [hk, hk', ↓reduceDIte, ChartPoint.gam, diagAct, p.rows_yIdx]
    rfl
  · have hk' : ¬ k < p.rowsY.length := by rw [p.rowsY_length]; exact hk
    simp only [hk, hk', ↓reduceDIte]

/-- The `ζ`-part of `Γ(l, r)` is the row direction of the chart of `H` at `l`. -/
theorem ChartPoint.outZ_gam (p : ChartPoint R n h a a' z)
    (l r : Fin n → Matrix (Fin h) (Fin h) R) : outZ (p.gam l r) = rowDir p.rowsZ l := by
  funext k
  unfold outZ
  rw [rowDir_apply]
  by_cases hk : k < paramCount a (Fin.revPerm * a')
  · have hk' : k < p.rowsZ.length := by rw [p.rowsZ_length]; exact hk
    simp only [hk, hk', ↓reduceDIte, ChartPoint.gam, diagAct, p.rows_zIdx]
    rfl
  · have hk' : ¬ k < p.rowsZ.length := by rw [p.rowsZ_length]; exact hk
    simp only [hk, hk', ↓reduceDIte]

/-- The chart of `F` in the diagonal directions. -/
theorem ChartPoint.dA_gam (p : ChartPoint R n h a a' z) (l r : Fin n → Matrix (Fin h) (Fin h) R) :
    p.dA (p.gam l r) = diagonal l * p.gA -
      p.gA * diagonal fun k => l (selPerm (insertionWord a) (scanChoices a z) k) := by
  have e := chartDiff_rowDir 1 (insertionWord a) (scanChoices a z)
    (fun k => (p.unit_x k).unit) l
  have hx : unitVals (fun k => (p.unit_x k).unit) = p.x := funext fun k => (p.unit_x k).unit_spec
  rw [hx] at e
  simp only [Equiv.Perm.one_apply, one_mul] at e
  rw [ChartPoint.dA, p.outX_gam]
  exact e

/-- The chart of `G` in the diagonal directions. -/
theorem ChartPoint.dB_gam (p : ChartPoint R n h a a' z) (l r : Fin n → Matrix (Fin h) (Fin h) R) :
    p.dB (p.gam l r) = diagonal r * p.gB -
      p.gB * diagonal fun k => r (selPerm (insertionWord a') (scanChoices a' z) k) := by
  have e := chartDiff_rowDir 1 (insertionWord a') (scanChoices a' z)
    (fun k => (p.unit_y k).unit) r
  have hy : unitVals (fun k => (p.unit_y k).unit) = p.y := funext fun k => (p.unit_y k).unit_spec
  rw [hy] at e
  simp only [Equiv.Perm.one_apply, one_mul] at e
  rw [ChartPoint.dB, p.outY_gam]
  exact e

/-- The chart of `H` in the diagonal directions. -/
theorem ChartPoint.dC_gam (p : ChartPoint R n h a a' z) (l r : Fin n → Matrix (Fin h) (Fin h) R) :
    p.dC (p.gam l r) = diagonal l * p.gC - p.gC * diagonal fun k =>
      l (selPerm (insertionWord a) (scanChoices a (Fin.revPerm * a')) k) := by
  have e := chartDiff_rowDir 1 (insertionWord a) (scanChoices a (Fin.revPerm * a'))
    (fun k => (p.unit_ζ k).unit) l
  have hz : unitVals (fun k => (p.unit_ζ k).unit) = p.ζ := funext fun k => (p.unit_ζ k).unit_spec
  rw [hz] at e
  simp only [Equiv.Perm.one_apply, one_mul] at e
  rw [ChartPoint.dC, p.outZ_gam]
  exact e

/-- The diagonal factor in the diagonal directions: `δτ = (P l P) τ - τ r`. -/
theorem ChartPoint.dTau_gam (p : ChartPoint R n h a a' z)
    (l r : Fin n → Matrix (Fin h) (Fin h) R) :
    p.dTau (p.gam l r) = diagonal (fun k => l (Fin.revPerm k)) * p.τ - p.τ * diagonal r := by
  ext i j : 1
  by_cases hij : i = j
  · subst hij
    rw [ChartPoint.dTau, diagonal_apply_eq, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, ChartPoint.gam, diagAct, p.rows_tIdx]
    simp only [ChartPoint.tauRow, Fin.eta, Sum.elim_inl, Sum.elim_inr, adConj_apply,
      Matrix.sub_mul, Matrix.mul_assoc, IsUnit.unit_spec, IsUnit.val_inv_mul, Matrix.mul_one,
      Fin.revPerm_apply]
  · rw [ChartPoint.dTau, diagonal_apply_ne _ hij, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, p.diag_τ.1 i j hij, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- **The diagonal action solves the linearized system**: `(l g - g r, Γ(l, r))`. -/
theorem ChartPoint.linTangent_gam (p : ChartPoint R n h a a' z)
    (l r : Fin n → Matrix (Fin h) (Fin h) R) :
    LinTangent p (diagonal l * p.T - p.T * diagonal r) (p.gam l r) := by
  set L : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) := diagonal l
  set Rr : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) := diagonal r
  set D1 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
    diagonal fun k => l (selPerm (insertionWord a) (scanChoices a z) k)
  set D2 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
    diagonal fun k => r (selPerm (insertionWord a') (scanChoices a' z) k)
  set D3 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
    diagonal fun k => l (selPerm (insertionWord a) (scanChoices a (Fin.revPerm * a')) k)
  have hd : ∀ d : Fin n → Matrix (Fin h) (Fin h) R, IsUpper (diagonal d) :=
    fun d => isUpper_of_diag fun r c h => diagonal_apply_ne _ h
  have hsub : ∀ M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), IsUpper M → IsUpper N →
      IsUpper (M - N) := fun M N hM hN r c h => by rw [Matrix.sub_apply, hM r c h, hN r c h,
        sub_zero]
  have hcomm : ∀ (d : Fin n → Matrix (Fin h) (Fin h) R) (M : Matrix (Fin n) (Fin n)
      (Matrix (Fin h) (Fin h) R)), IsUpperUni M →
      IsStrictUpperTri (diagonal d * M - M * diagonal d) :=
    fun d M hM r c hcr => by
      rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rcases hcr.lt_or_eq with hlt | heq
      · rw [hM.1 r c hlt, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      · subst heq; rw [hM.2 c, Matrix.mul_one, Matrix.one_mul, sub_self]
  refine ⟨D1 * p.b - p.b * D2, L * p.U - p.U * L, Rr * p.V - p.V * Rr, D3 * p.c - p.c * D1,
    hsub _ _ ((hd _).mul p.borel_b.1) (p.borel_b.1.mul (hd _)), hcomm l p.U p.upper_U,
    hcomm r p.V p.upper_V, hsub _ _ ((hd _).mul p.borel_c.1) (p.borel_c.1.mul (hd _)), ?_, ?_, ?_⟩
  · have hp : ∀ X, p.T * (p.gB * X) = p.gA * (p.b * X) := fun X => by
      rw [← Matrix.mul_assoc, p.pair, Matrix.mul_assoc]
    rw [p.dA_gam, p.dB_gam]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hp]
    rw [p.pair]
    abel
  · rw [p.dA_gam, p.dC_gam]
    simp only [ChartPoint.gA]
    rw [p.third]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · have hLP : ∀ X, L * (permBlock Fin.revPerm * X) =
        permBlock Fin.revPerm * (diagonal (fun k => l (Fin.revPerm k)) * X) := fun X => by
      rw [← Matrix.mul_assoc, diagonal_mul_permBlock, Matrix.mul_assoc]
    rw [p.dTau_gam, p.factor]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hLP]
    abel

end Counting
