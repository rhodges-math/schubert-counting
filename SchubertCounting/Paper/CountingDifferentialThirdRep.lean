module

public import SchubertCounting.Paper.CountingDifferentialThirdParts
public import SchubertCounting.Paper.CountingDifferentialThirdBook

/-!
# The upper-side representative (the differential identity, the third flag)

For a covector `ψ` supported on `ζ`, `zPull ψ` is the covector `N ↦ ⟨ψ_ζ, ξ_ζ(N)⟩` on upper `N`,
with `ξ_ζ(N)` the `ζ`-part of the unique solution of the upper analogue of the tangent isomorphism
of the pair. Over a field it has a representative `μ` with `tr (μ N U) = zPull ψ N` for upper `N`
and `gA⁻¹ U μ gA` strictly upper (`exists_upperRep`); the diagonal action shows `diag (U μ) = 0`
(`upperRep_diag`).
-/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- The upper part is additive. -/
theorem projGe_add {α : Type*} [AddZeroClass α] (M N : Matrix (Fin n) (Fin n) α) :
    projGe (M + N) = projGe M + projGe N := by
  ext i j; simp only [projGe_apply, Matrix.add_apply]; split_ifs <;> simp

/-- The upper part is linear. -/
theorem projGe_smul (t : R) (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    projGe (t • M) = t • projGe M := by
  ext i j : 1; simp only [projGe_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- The upper part is upper. -/
theorem isUpper_projGe (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    IsUpper (projGe M) := fun r c hcr => by simp [not_le.mpr hcr]

/-- The covector `N ↦ ⟨ψ_ζ, ξ_ζ(N_≥)⟩`, with `ξ_ζ` the `ζ`-part of `upperSol`. -/
noncomputable def zPull (p : ChartPoint R n h a a' z) (hupper : UpperTangentIso p)
    (ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →ₗ[R] R where
  toFun N := ∑ k : Fin (paramCount a (Fin.revPerm * a')),
    (outZ ψ k * (upperSol p hupper (projGe N)).2 k).trace
  map_add' N N' := by
    rw [projGe_add, upperSol_add hupper (isUpper_projGe N) (isUpper_projGe N'),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Prod.snd_add, Pi.add_apply, Matrix.mul_add, Matrix.trace_add]
  map_smul' t N := by
    rw [projGe_smul, upperSol_smul hupper (isUpper_projGe N), RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Prod.smul_snd, Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- `zPull ψ N` from a solution of the upper relation with `ζ`-part `ξ_ζ`. -/
theorem zPull_eq {p : ChartPoint R n h a a' z} (hupper : UpperTangentIso p)
    (ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R)
    {N β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hN : IsUpper N) (hβ : IsUpper β)
    {ξ} (e : UpperRel p ξ N β) :
    zPull p hupper ψ N = ∑ k : Fin (paramCount a (Fin.revPerm * a')), (outZ ψ k * ξ.2 k).trace := by
  change ∑ k : Fin (paramCount a (Fin.revPerm * a')),
    (outZ ψ k * (upperSol p hupper (projGe N)).2 k).trace = _
  rw [hN.projGe_eq, upperSol_eq hupper hN ⟨β, hβ, e⟩]

/-- `zPull ψ` vanishes where the solution has no `ζ`-part. -/
theorem zPull_eq_zero {p : ChartPoint R n h a a' z} (hupper : UpperTangentIso p)
    (ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R)
    {N β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)} (hN : IsUpper N) (hβ : IsUpper β)
    {ξx} (e : UpperRel p (ξx, 0) N β) : zPull p hupper ψ N = 0 := by
  rw [zPull_eq hupper ψ hN hβ e]
  simp

/-- **No `ζ`-part on the diagonal**: for diagonal `N` the `ζ`-part of the solution vanishes
(the diagonal action `Γ`). -/
theorem zPull_diagonal {p : ChartPoint R n h a a' z} (hupper : UpperTangentIso p)
    (ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) (d : Fin n → Matrix (Fin h) (Fin h) R) :
    zPull p hupper ψ (diagonal d) = 0 := by
  have hd : ∀ d : Fin n → Matrix (Fin h) (Fin h) R, IsUpper (diagonal d) :=
    fun d => isUpper_of_diag fun r c h => diagonal_apply_ne _ h
  set ξx : Fin (paramCount a z) → Matrix (Fin h) (Fin h) R := fun k => outX (p.gam d 0) k.1
  have hx : extendZero ξx = outX (p.gam d 0) := funext fun k => by
    by_cases hk : k < paramCount a z <;> simp [extendZero, ξx, outX, hk]
  refine zPull_eq_zero hupper ψ (hd d)
    (β := -diagonal fun k => d (selPerm (insertionWord a) (scanChoices a z) k))
    (fun r c h => by rw [Matrix.neg_apply, diagonal_apply_ne _ (ne_of_lt h).symm, neg_zero])
    (ξx := ξx) ?_
  unfold UpperRel
  rw [hx]
  have e := p.dA_gam d 0
  simp only [ChartPoint.dA] at e
  rw [e]
  simp only [extendZero_zero, chartDiff_zero, Matrix.mul_zero, Matrix.zero_mul, sub_eq_add_neg,
    Matrix.mul_neg, neg_zero, add_zero]

section Field

variable {K : Type*} [Field K]

/-- **The upper-side representative**: over a field, `zPull ψ` has a representative `μ` with
`tr (μ N U) = zPull ψ N` for upper `N` and `gA⁻¹ U μ gA` strictly upper. -/
theorem exists_upperRep (p : ChartPoint K n h a a' z) (hupper : UpperTangentIso p)
    (ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) K)
    {gAi : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)} (hgAi : gAi * p.gA = 1) :
    ∃ μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K),
      (∀ N, IsUpper N → btr (μ * (N * p.U)) = zPull p hupper ψ N) ∧
        IsStrictUpperTri (gAi * p.U * μ * p.gA) := by
  obtain ⟨Ui, -, -, hUUi⟩ := p.upper_U.inUpperBorel.exists_inv
  let A : (Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) ×
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) →ₗ[K]
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K) :=
    { toFun := fun m => projGe m.1 * p.U + p.gA * projGe m.2 * gAi * p.U
      map_add' := fun m m' => by
        simp only [Prod.fst_add, Prod.snd_add, projGe_add, Matrix.mul_add, Matrix.add_mul]
        abel
      map_smul' := fun t m => by
        simp only [Prod.smul_fst, Prod.smul_snd, projGe_smul, Matrix.mul_smul,
          Matrix.smul_mul, RingHom.id_apply, smul_add] }
  have hker : ∀ m, A m = 0 → ((zPull p hupper ψ).comp (LinearMap.fst K _ _)) m = 0 := by
    intro m hm
    change projGe m.1 * p.U + p.gA * projGe m.2 * gAi * p.U = 0 at hm
    have h0 := congrArg (· * Ui) hm
    simp only [Matrix.add_mul, Matrix.mul_assoc, hUUi, Matrix.mul_one, Matrix.zero_mul] at h0
    have hN : projGe m.1 = -(p.gA * (projGe m.2 * gAi)) := eq_neg_of_add_eq_zero_left h0
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply]
    change ∑ k : Fin (paramCount a (Fin.revPerm * a')),
      (outZ ψ k * (upperSol p hupper (projGe m.1)).2 k).trace = 0
    have hs : upperSol p hupper (projGe m.1) = 0 :=
      upperSol_eq hupper (isUpper_projGe _) ⟨projGe m.2, isUpper_projGe _, by
        unfold UpperRel
        rw [hN]
        simp [extendZero_zero, chartDiff_zero, Matrix.mul_assoc, hgAi]⟩
    simp [hs]
  obtain ⟨μ, hμ⟩ := exists_btr_eq_comp A _ hker
  refine ⟨μ, fun N hN => ?_, fun i j hji => eq_zero_of_trace_mul fun M => ?_⟩
  · have e := hμ (N, 0)
    change btr (μ * (projGe N * p.U + p.gA * projGe 0 * gAi * p.U)) = zPull p hupper ψ N at e
    have h0 : projGe (0 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = 0 := by
      ext i j : 1; simp
    simp only [h0, Matrix.mul_zero, Matrix.zero_mul, add_zero, hN.projGe_eq] at e
    exact e
  · have hup : IsUpper (single j i M) := fun r c hcr => by
      rw [single_apply]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; exact absurd hji (not_le.mpr hcr)
      · rfl
    have e := hμ (0, single j i M)
    change btr (μ * (projGe 0 * p.U + p.gA * projGe (single j i M) * gAi * p.U)) =
      zPull p hupper ψ 0 at e
    have h0 : projGe (0 : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) K)) = 0 := by
      ext i j : 1; simp
    rw [map_zero, hup.projGe_eq, h0, Matrix.zero_mul, zero_add,
      show μ * (p.gA * single j i M * gAi * p.U) = (μ * p.gA * single j i M) * (gAi * p.U) by
        simp only [Matrix.mul_assoc], btr_mul_comm,
      show gAi * p.U * (μ * p.gA * single j i M) = gAi * p.U * μ * p.gA * single j i M by
        simp only [Matrix.mul_assoc], btr_mul_single] at e
    exact e

end Field

/-- **`diag (U μ) = 0`** for the upper-side representative. -/
theorem upperRep_diag {p : ChartPoint R n h a a' z} (hupper : UpperTangentIso p)
    {ψ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    {μ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hμ : ∀ N, IsUpper N → btr (μ * (N * p.U)) = zPull p hupper ψ N) (k : Fin n) :
    (p.U * μ) k k = 0 := by
  refine eq_zero_of_trace_mul fun M => ?_
  set d : Fin n → Matrix (Fin h) (Fin h) R := Pi.single k M
  have e := hμ (diagonal d) (isUpper_of_diag fun r c h => diagonal_apply_ne _ h)
  rw [zPull_diagonal, show μ * (diagonal d * p.U) = μ * diagonal d * p.U by
    rw [Matrix.mul_assoc], btr_mul_comm, ← Matrix.mul_assoc, btr_mul_diagonal,
    Finset.sum_eq_single k (fun m _ hm => by simp [d, hm]) (by simp)] at e
  simpa [d] using e

end Counting
