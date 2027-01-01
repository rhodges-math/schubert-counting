module

public import SchubertCounting.Paper.CountingFormulaSpace
public import SchubertCounting.Paper.CountingDifferentialExistLift
public import SchubertCounting.Paper.CountingPerturbScaledUnique

/-! # Ring-valued incidence and fixed-target tangent lifts of a Richardson pair -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n : ℕ} {a a' z : Equiv.Perm (Fin n)}

private theorem spaceElem_lower_ring (s : AllowedPos z → R) :
    ∀ r c, r < c → spaceElem s r c = 0 := by
  intro r c hrc
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  exact absurd (h2 ▸ h1 ▸ f.1.col_le_row) (not_le.2 hrc)

private theorem spaceElem_perm_upper_ring (s : AllowedPos z → R) (i j : Fin n)
    (hji : j < i) : spaceElem s (z i) (z j) = 0 := by
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨h1, h2⟩
  have hf := f.2
  rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hf
  exact absurd hf (not_le.2 hji)

/-- The backward incidence construction works over a commutative ring when the target
has unit diagonal. This includes the dual-number ring of any field. -/
theorem chart_pair_of_param_rows
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) R} (hT : ∀ r c, r < c → T r c = 0)
    (hTd : ∀ k, IsUnit (T k k)) {q : Fin (numParams a a' z) → R}
    {s : AllowedPos z → R} (hs : ∀ e : LowerPos n, T e.row e.col = (paramMatrix a a' z q *ᵥ s) e) :
    ∃ b : Matrix (Fin n) (Fin n) R, InUpperBorel b ∧
      T * chartMatrix a' z (yPart (paramCount a z) q) =
        chartMatrix a z (xPart (paramCount a z) q) * b := by
  rw [chartMatrix_eq hz, chartMatrix_eq hz']
  have hX := isLowerUni_shearX hz (xPart (paramCount a z) q)
  have hYi := isLowerUni_shearXInv hz' (yPart (paramCount a z) q)
  set X := shearX a z (xPart (paramCount a z) q)
  set Y := shearX a' z (yPart (paramCount a z) q)
  set Yi := shearXInv a' z (yPart (paramCount a z) q)
  have hYiY : Yi * Y = 1 := shearXInv_mul_shearX _ _ _
  have hT' : T = X * spaceElem s * Yi := by
    ext r c
    rcases lt_or_ge r c with hrc | hcr
    · rw [hT r c hrc, lower_mul (lower_mul hX.1 (spaceElem_lower_ring s)) hYi.1 r c hrc]
    · have h := hs (LowerPos.mk r c hcr)
      change T r c = (spaceMap (z := z) X Yi *ᵥ s) (LowerPos.mk r c hcr) at h
      rw [← mul_spaceElem_mul_eq] at h
      exact h
  have hdiag (k : Fin n) : spaceElem s k k = T k k := by
    rw [hT', lower_mul_diag (lower_mul hX.1 (spaceElem_lower_ring s)) hYi.1,
      lower_mul_diag hX.1 (spaceElem_lower_ring s), hX.2, hYi.2, one_mul, mul_one]
  refine ⟨Matrix.of fun i j => spaceElem s (z i) (z j), ⟨fun i j hji => ?_, fun k => ?_⟩, ?_⟩
  · exact spaceElem_perm_upper_ring s i j hji
  · simp only [Matrix.of_apply, hdiag]
    exact hTd _
  · ext r c
    rw [← Matrix.mul_assoc, mul_permBlock_apply, hT', Matrix.mul_assoc _ Yi, hYiY,
      Matrix.mul_one, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp z]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_permBlock_apply, Matrix.of_apply]

private theorem chart_lift_directions {K : Type*} [Field K] {h : ℕ}
    {a z : Equiv.Perm (Fin n)}
    (q : ℕ → Matrix (Fin h) (Fin h) K) (hq : ∀ j, IsUnit (q j))
    (qDual : ℕ → Matrix (Fin h) (Fin h) (DualNumber K)) (hbase : ∀ j, fstBlk (qDual j) = q j) :
    ∃ ξ : Fin (paramCount a z) → Matrix (Fin h) (Fin h) K,
      fstMat (chartMatrix a z qDual) = chartMatrix a z q ∧
      epsMat (chartMatrix a z qDual) =
        chartDiff (insertionWord a) (scanChoices a z) q (extendZero ξ) ∧
      ∀ j : Fin (paramCount a z), epsBlk (qDual j) = ξ j * q j := by
  let ξ (j : Fin (paramCount a z)) := epsBlk (qDual j) * (↑(hq j).unit⁻¹ : Matrix (Fin h) (Fin h) K)
  have heps (j : Fin (paramCount a z)) : epsBlk (qDual j) = ξ j * q j := by
    change _ = epsBlk (qDual j) * (↑(hq j).unit⁻¹ : Matrix (Fin h) (Fin h) K) * q j
    have hu : (↑(hq j).unit⁻¹ : Matrix (Fin h) (Fin h) K) * q j = 1 := by
      let u := (hq j).unit
      calc
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K) * q j = ↑u⁻¹ * ↑u :=
          congrArg (fun A => (↑u⁻¹ : Matrix (Fin h) (Fin h) K) * A) (hq j).unit_spec.symm
        _ = 1 := Units.inv_mul u
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  have hc : chartMatrix a z qDual = chartMatrix a z (varyParams q (extendZero ξ)) := by
    apply factorProd_congr
    intro j hj
    rw [omitCount_chart] at hj
    apply blk_ext_dual
    · rw [hbase, fstBlk_varyParams]
    · rw [epsBlk_varyParams, extendZero, dite_eq_left hj]
      exact heps ⟨j, hj⟩
  refine ⟨ξ, ?_, ?_, heps⟩
  · rw [hc]
    exact fstMat_factorProd _ _ _ _
  · rw [hc]
    exact epsMat_factorProd _ _ _ _

/-- A fixed-target lift of a transverse Richardson pair to the dual numbers has
zero parameter variation in both charts. -/
theorem fixed_pair_lift_eps_zero {K : Type*} [Field K] {h : ℕ}
    (p : ChartPoint K n h a a' z) (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hp : PairInjective p)
    (xDual yDual : ℕ → Matrix (Fin h) (Fin h) (DualNumber K))
    (hx : ∀ j, fstBlk (xDual j) = p.x j) (hy : ∀ j, fstBlk (yDual j) = p.y j)
    (bDual : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber K)))
    (hb : InUpperBorel bDual)
    (he : dualMat p.T 0 * chartMatrix a' z yDual = chartMatrix a z xDual * bDual) :
    (∀ j : Fin (paramCount a z), epsBlk (xDual j) = 0) ∧
      ∀ j : Fin (paramCount a' z), epsBlk (yDual j) = 0 := by
  obtain ⟨ξx, hfx, hex, hhx⟩ := chart_lift_directions (a := a) (z := z) p.x p.unit_x xDual hx
  obtain ⟨ξy, hfy, hey, hhy⟩ := chart_lift_directions (a := a') (z := z) p.y p.unit_y yDual hy
  have hfst := congrArg fstMat he
  rw [fstMat_mul, fstMat_mul, fstMat_dualMat, hfx, hfy] at hfst
  change p.T * p.gB = p.gA * fstMat bDual at hfst
  rw [p.pair] at hfst
  let Xi := shearXInv a z p.x
  let Gi := permBlock z⁻¹ * Xi
  have hGi : Gi * p.gA = 1 := by
    change (permBlock z⁻¹ * shearXInv a z p.x) * chartMatrix a z p.x = 1
    rw [chartMatrix_eq hz, Matrix.mul_assoc, ← Matrix.mul_assoc (shearXInv a z p.x),
      shearXInv_mul_shearX, Matrix.one_mul, permBlock_mul, inv_mul_cancel, permBlock_one]
  have hbbase : fstMat bDual = p.b := by
    have h' := congrArg (fun A => Gi * A) hfst.symm
    simpa only [← Matrix.mul_assoc Gi, hGi, Matrix.one_mul] using h'
  have heps := congrArg epsMat he
  rw [epsMat_mul, epsMat_mul, fstMat_dualMat, epsMat_dualMat, Matrix.zero_mul, add_zero,
    hfx, hex, hey, hbbase] at heps
  obtain ⟨bi, hbi, -, hbbi⟩ := p.borel_b.exists_inv
  have hep : IsUpper (epsMat bDual) := fun i j hij => by
    change epsBlk (bDual i j) = 0
    rw [hb.1 i j hij, epsBlk_zero]
  let β := -(bi * epsMat bDual)
  have hβ : IsUpper β := fun i j hij => by
    dsimp only [β]
    rw [Matrix.neg_apply, (hbi.1.mul hep) i j hij, neg_zero]
  have es : chartDiff (insertionWord a) (scanChoices a z) p.x (extendZero ξx) * p.b -
      p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y (extendZero ξy) =
        p.gA * p.b * β := by
    rw [heps]
    dsimp only [β]
    rw [Matrix.mul_neg, Matrix.mul_assoc p.gA p.b, ← Matrix.mul_assoc p.b bi, hbbi, Matrix.one_mul]
    abel
  obtain ⟨hξx, hξy⟩ := hp ξx ξy β hβ es
  exact ⟨fun j => by rw [hhx j, hξx]; simp, fun j => by rw [hhy j, hξy]; simp⟩

end Counting
