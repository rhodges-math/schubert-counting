module

public import SchubertCounting.Paper.CountingDifferentialSystem

/-!
# Uniqueness and linearity of the differential (the differential identity)

Every tangent vector of the three charts satisfies the linearized system (`IsTangentAt.linTangent`).
The system is linear (`LinTangent.lincomb`), and with `δg = 0` it forces `ξ = 0`
(`LinTangent.eq_zero`): the factorization (4.3) gives `δU = 0`, `δτ = 0` (a strictly upper, a
diagonal and a strictly lower matrix with zero sum), then the tangent isomorphism of the pair in
chart coordinates gives `ξ_x = ξ_y = 0`, and its upper analogue gives `ξ_ζ = 0`. Hence `D` is well
defined and linear.
-/

@[expose] public section

namespace Counting

open Matrix DualNumber BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- At a tangent vector the diagonal factor moves by `δτ = diag(ξ_τ τ)`. -/
theorem epsMat_tau {p : ChartPoint R n h a a' z} (p' : ChartPoint (DualNumber R) n h a a' z)
    {ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hξ : ∀ i, p'.outBlocks i =
      (1 + (ε : DualNumber R) • liftBlk (ξ i)) * liftBlk (p.outBlocks i)) :
    epsMat p'.τ = p.dTau ξ := by
  ext i j : 1
  by_cases hij : i = j
  · subst hij
    have e := hξ (tIdx i.1 i.2)
    simp only [ChartPoint.outBlocks, outList_tIdx, diagBlocks, i.isLt, ↓reduceDIte,
      Fin.eta] at e
    show epsBlk (p'.τ i i) = (diagonal fun j : Fin n => ξ (tIdx j.1 j.2) * p.τ j j) i i
    rw [diagonal_apply_eq, e]
    exact epsBlk_varyParams (fun _ => p.τ i i) (fun _ => ξ (tIdx i.1 i.2)) 0
  · show epsBlk (p'.τ i j) = (diagonal fun j : Fin n => ξ (tIdx j.1 j.2) * p.τ j j) i j
    rw [p'.diag_τ.1 i j hij, epsBlk_zero, diagonal_apply_ne _ hij]

/-- An upper unitriangular matrix over `R[ε]` has strictly upper `ε`-part. -/
theorem epsMat_strict_of_upperUni
    {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))} (hM : IsUpperUni M) :
    IsStrictUpperTri (epsMat M) := fun r c hcr => by
  obtain ⟨h1, h2⟩ := hM.epsMat
  rcases hcr.lt_or_eq with hlt | heq
  · exact h1 r c hlt
  · subst heq; exact h2 c

/-- **Tangent vectors satisfy the linearized system.** -/
theorem IsTangentAt.linTangent {p : ChartPoint R n h a a' z}
    {δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (hp : IsTangentAt p δT ξ) :
    LinTangent p δT ξ := by
  obtain ⟨δb, hδb, hP⟩ := hp.pair_eps
  obtain ⟨p', -, hδT, hU, hV, hτ, -, hc, hξ⟩ := hp
  refine ⟨δb, epsMat p'.U, epsMat p'.V, epsMat p'.c, hδb, epsMat_strict_of_upperUni p'.upper_U,
    epsMat_strict_of_upperUni p'.upper_V, p'.borel_c.1.epsMat, hP, ?_, ?_⟩
  · have e := congrArg epsMat p'.third
    rw [epsMat_mul, epsMat_mul, fstMat_mul, IsTangentAt.chart_x p' hξ,
      IsTangentAt.chart_ζ p' hξ, epsMat_factorProd, epsMat_factorProd, fstMat_factorProd, hU,
      hc] at e
    rw [ChartPoint.dA, ChartPoint.dC, e, Matrix.add_mul]
    simp only [chartMatrix]
    abel
  · have e := congrArg epsMat p'.factor
    simp only [epsMat_mul, fstMat_mul, fstMat_permBlock, epsMat_permBlock, hU, hV, hτ, hδT,
      epsMat_tau p' hξ, Matrix.mul_assoc] at e
    rw [e]
    simp only [Matrix.zero_mul, add_zero, Matrix.mul_add, Matrix.mul_assoc]
    abel

/-- The `x`-part of a linear combination. -/
theorem outX_lincomb (ξ ξ' : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) (t : R) :
    outX (fun i => t • ξ i + ξ' i) = fun k => t • outX ξ k + outX ξ' k := by
  funext k; unfold outX; split_ifs <;> simp

/-- The `y`-part of a linear combination. -/
theorem outY_lincomb (ξ ξ' : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) (t : R) :
    outY (fun i => t • ξ i + ξ' i) = fun k => t • outY ξ k + outY ξ' k := by
  funext k; unfold outY; split_ifs <;> simp

/-- The `ζ`-part of a linear combination. -/
theorem outZ_lincomb (ξ ξ' : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) (t : R) :
    outZ (fun i => t • ξ i + ξ' i) = fun k => t • outZ ξ k + outZ ξ' k := by
  funext k; unfold outZ; split_ifs <;> simp

/-- **The linearized system is linear.** -/
theorem LinTangent.lincomb {p : ChartPoint R n h a a' z}
    {δT δT' : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    {ξ ξ' : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R} (t : R)
    (h1 : LinTangent p δT ξ) (h2 : LinTangent p δT' ξ') :
    LinTangent p (t • δT + δT') (fun i => t • ξ i + ξ' i) := by
  obtain ⟨δb, δU, δV, δc, hb, hU, hV, hc, eP, eTh, eF⟩ := h1
  obtain ⟨δb', δU', δV', δc', hb', hU', hV', hc', eP', eTh', eF'⟩ := h2
  have hA : p.dA (fun i => t • ξ i + ξ' i) = t • p.dA ξ + p.dA ξ' := by
    rw [ChartPoint.dA, outX_lincomb, chartDiff_lincomb]; rfl
  have hB : p.dB (fun i => t • ξ i + ξ' i) = t • p.dB ξ + p.dB ξ' := by
    rw [ChartPoint.dB, outY_lincomb, chartDiff_lincomb]; rfl
  have hC : p.dC (fun i => t • ξ i + ξ' i) = t • p.dC ξ + p.dC ξ' := by
    rw [ChartPoint.dC, outZ_lincomb, chartDiff_lincomb]; rfl
  have hT : p.dTau (fun i => t • ξ i + ξ' i) = t • p.dTau ξ + p.dTau ξ' := by
    ext i j : 1
    by_cases hij : i = j
    · subst hij; simp [ChartPoint.dTau, Matrix.add_mul]
    · simp [ChartPoint.dTau, diagonal_apply_ne _ hij]
  refine ⟨t • δb + δb', t • δU + δU', t • δV + δV', t • δc + δc',
    fun r c hrc => by simp [hb r c hrc, hb' r c hrc],
    fun r c hrc => by simp [hU r c hrc, hU' r c hrc],
    fun r c hrc => by simp [hV r c hrc, hV' r c hrc],
    fun r c hrc => by simp [hc r c hrc, hc' r c hrc],
    ?_, ?_, ?_⟩
  · rw [hA, hB]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    calc _ = t • (δT * p.gB + p.T * p.dB ξ) + (δT' * p.gB + p.T * p.dB ξ') := by
            rw [smul_add]; abel
      _ = t • (p.dA ξ * p.b + p.gA * δb) + (p.dA ξ' * p.b + p.gA * δb') := by rw [eP, eP']
      _ = _ := by rw [smul_add]; abel
  · rw [hA, hC, eTh, eTh']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  · rw [hT, eF, eF']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel

/-- Lists extended by zero from the zero list vanish. -/
theorem extendZero_zero {B : Type*} [Zero B] (d : ℕ) :
    extendZero (0 : Fin d → B) = fun _ => 0 := funext fun k => by simp [extendZero]

/-- **Uniqueness of the differential.** By (4.3), the tangent isomorphism of the pair and its upper
analogue, the linearized system with `δg = 0` has only the solution `ξ = 0`. -/
theorem LinTangent.eq_zero {p : ChartPoint R n h a a' z} (hpair : PairTangentIso p)
    (hupper : UpperTangentIso p) {ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}
    (hξ : LinTangent p 0 ξ) : ξ = 0 := by
  obtain ⟨δb, δU, δV, δc, hb, hU, hV, hc, eP, eTh, eF⟩ := hξ
  obtain ⟨Ui, hUi, hUiU, hUUi⟩ := p.upper_U.inUpperBorel.exists_inv
  obtain ⟨Vi, hVi, -, hVVi⟩ := p.upper_V.inUpperBorel.exists_inv
  obtain ⟨τi, hτid, hττi, hτiτ⟩ := p.diag_τ.exists_inv
  obtain ⟨bi, hbi, -, hbbi⟩ := p.borel_b.exists_inv
  obtain ⟨ci, hci, -, hcci⟩ := p.borel_c.exists_inv
  set P : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) := permBlock Fin.revPerm with hPdef
  have hPP : P * P = 1 := permBlock_rev_mul_self
  have h1 : ∀ X, p.V * (Vi * X) = X := fun X => by rw [← Matrix.mul_assoc, hVVi, Matrix.one_mul]
  have h2 : ∀ X, Ui * (p.U * X) = X := fun X => by rw [← Matrix.mul_assoc, hUiU, Matrix.one_mul]
  have h3 : ∀ X, p.τ * (τi * X) = X := fun X => by rw [← Matrix.mul_assoc, hττi, Matrix.one_mul]
  have h4 : ∀ X, P * (P * X) = X := fun X => by rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
  -- the factorization: `0 = U⁻¹δU + P (δτ τ⁻¹) P + P τ (δV V⁻¹) τ⁻¹ P`
  have key : Ui * δU + P * (p.dTau ξ * τi) * P + P * (p.τ * (δV * Vi) * τi) * P = 0 := by
    have e0 : Ui * (δU * P * p.τ * p.V + p.U * P * p.dTau ξ * p.V + p.U * P * p.τ * δV) * Vi *
        τi * P = 0 := by rw [← eF]; simp
    rw [← e0]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h1, h2, h3, hPP, Matrix.mul_one]
  have hτu : IsUpper p.τ := isUpper_of_diag p.diag_τ.1
  have hdiag : ∀ r c : Fin n, r ≠ c → (P * (p.dTau ξ * τi) * P) r c = 0 := fun r c hrc => by
    rw [hPdef, permBlock_mul_mul_permBlock_apply, ChartPoint.dTau, Matrix.diagonal_mul]
    rw [hτid _ _ (by simpa using hrc), Matrix.mul_zero]
  obtain ⟨hS0, hD0, -⟩ := eq_zero_of_tri_sum (hUi.1.mul_strict hU) hdiag
    (IsStrictUpperTri.rev_conj ((hτu.mul_strict (hV.mul_upper hVi.1)).mul_upper
      (isUpper_of_diag hτid))) key
  have hU0 : δU = 0 := by
    rw [← Matrix.one_mul δU, ← hUUi, Matrix.mul_assoc, hS0, Matrix.mul_zero]
  have h5 : p.dTau ξ * τi = 0 := by
    have e1 : p.dTau ξ * τi = P * (P * (p.dTau ξ * τi) * P) * P := by
      simp only [Matrix.mul_assoc, hPP, Matrix.mul_one, h4]
    rw [e1, hD0, Matrix.mul_zero, Matrix.zero_mul]
  have hτ0 : p.dTau ξ = 0 := by
    rw [← Matrix.mul_one (p.dTau ξ), ← hτiτ, ← Matrix.mul_assoc, h5, Matrix.zero_mul]
  have ht : ∀ j (hj : j < n), ξ (tIdx j hj) = 0 := fun j hj => by
    have e1 := congrFun (congrFun hτ0 ⟨j, hj⟩) ⟨j, hj⟩
    rw [ChartPoint.dTau, diagonal_apply_eq] at e1
    exact (IsUnit.mul_left_eq_zero (p.diag_τ.2 _)).mp e1
  -- the pair
  have hP0 : p.T * p.dB ξ = p.dA ξ * p.b + p.gA * δb := by simpa using eP
  obtain ⟨ξ0, -, huniq⟩ := hpair 0 fun _ _ _ => rfl
  have r1 : p.gA * p.b * -(bi * δb) = -(p.gA * δb) := by
    rw [Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc p.b, hbbi, Matrix.one_mul]
  have c1 := huniq (fun k => ξ (xIdx k.1 k.2), fun k => ξ (yIdx k.1 k.2))
    ⟨-(bi * δb), fun r c hrc => by rw [Matrix.neg_apply, (hbi.1.mul hb) r c hrc, neg_zero], by
      change p.dA ξ * p.b - p.T * p.dB ξ = _
      rw [hP0, r1, Matrix.zero_mul, zero_add]; abel⟩
  have c2 := huniq (0, 0) ⟨0, fun _ _ _ => rfl, by
    simp [extendZero_zero, chartDiff_zero]⟩
  have hxy := c1.trans c2.symm
  have hx : ∀ k hk, ξ (xIdx k hk) = 0 := fun k hk => by
    simpa using congrFun (congrArg Prod.fst hxy) ⟨k, hk⟩
  have hy : ∀ k hk, ξ (yIdx k hk) = 0 := fun k hk => by
    simpa using congrFun (congrArg Prod.snd hxy) ⟨k, hk⟩
  -- the third flag
  have hA0 : p.dA ξ = 0 := by
    have e1 : outX ξ = fun _ => 0 := by
      funext k; unfold outX; split_ifs with hk
      · exact hx k hk
      · rfl
    rw [ChartPoint.dA, e1, chartDiff_zero]
  rw [hA0, hU0, Matrix.zero_mul, Matrix.zero_mul, zero_add] at eTh
  have hTh0 : p.U * p.dC ξ * p.c = -(p.U * p.gC * δc) := eq_neg_of_add_eq_zero_left eTh.symm
  have r2 : p.gA * (ci * δc) = p.U * p.gC * δc := by
    simp only [ChartPoint.gA, ChartPoint.gC]
    rw [p.third, Matrix.mul_assoc _ p.c, ← Matrix.mul_assoc p.c, hcci, Matrix.one_mul]
  obtain ⟨ζ0, -, huniq'⟩ := hupper 0 fun _ _ _ => rfl
  have d1 := huniq' (0, fun k => ξ (zIdx k.1 k.2)) ⟨ci * δc, hci.1.mul hc, by
    change chartDiff _ _ p.x (extendZero 0) - p.U * p.dC ξ * p.c = _
    rw [extendZero_zero, chartDiff_zero, Matrix.zero_mul, zero_add, zero_sub, hTh0, neg_neg, r2]⟩
  have d2 := huniq' (0, 0) ⟨0, fun _ _ _ => rfl, by simp [extendZero_zero, chartDiff_zero]⟩
  have hz : ∀ k hk, ξ (zIdx k hk) = 0 := fun k hk => by
    simpa using congrFun (congrArg Prod.snd (d1.trans d2.symm)) ⟨k, hk⟩
  funext i
  rcases outIdx_cases i with ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact hy k hk
  · exact ht j hj
  · exact hz k hk
  · exact hx k hk

end Counting
