module

public import SchubertCounting.Paper.CountingPerturbThirdFlagChart

/-! # Scaling the arguments

The same implication holds with `b` replaced throughout by `λ b` for any nonzero central `λ` of
nonnegative value. Replacing every variable `b_s` by `λ b_s` (`scalePoly`) keeps the perturbing
blocks integral (`scaleBlk_int`), keeps their constant term `I_h` (`scaleBlk_const`), and commutes
with simultaneous conjugation (`scaleBlk_conj`). Hence the bound for the third chart applies
to the scaled family.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

section Scale

variable {K Γ₀ σ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] [Fintype σ]
  {v : AddValuation K Γ₀}

/-- The substitution `b ↦ λ b` of all variables. -/
noncomputable def scalePoly (l : K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.aeval fun s => MvPolynomial.C l * MvPolynomial.X s

/-- **Scaling by `λ` of nonnegative value keeps polynomials integral.** -/
theorem gaussVal_scalePoly_nonneg {l : K} (hl : 0 ≤ v l) {p : MvPolynomial σ K}
    (hp : 0 ≤ gaussVal v p) : 0 ≤ gaussVal v (scalePoly l p) := by
  rw [p.as_sum, map_sum]
  refine AddValuation.map_le_sum _ fun m _ => ?_
  rw [scalePoly, MvPolynomial.aeval_monomial, AddValuation.map_mul, Finsupp.prod]
  refine add_nonneg ?_ ?_
  · rw [MvPolynomial.algebraMap_eq, gaussVal_C]
    exact hp.trans (by rw [gaussVal_apply]; exact gaussFun_le_coeff p m)
  · refine Finset.prod_induction _ (fun x => 0 ≤ gaussVal v x) (fun x y hx hy => ?_) ?_
      (fun s _ => ?_)
    · rw [AddValuation.map_mul]
      exact add_nonneg hx hy
    · rw [AddValuation.map_one]
    · rw [AddValuation.map_pow, AddValuation.map_mul, gaussVal_C, gaussVal_X, add_zero]
      exact nsmul_nonneg hl _

omit [Fintype σ] in
/-- Scaling keeps the constant term. -/
theorem scalePoly_coeff_zero (l : K) (p : MvPolynomial σ K) :
    (scalePoly l p).coeff 0 = p.coeff 0 := by
  have key : ∀ p : MvPolynomial σ K,
      MvPolynomial.constantCoeff (scalePoly l p) = MvPolynomial.constantCoeff p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [scalePoly]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p s hp => rw [map_mul, map_mul, map_mul, hp]; simp [scalePoly]
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.constantCoeff_eq, key]

end Scale

section Conj

variable {K J ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Scaling commutes with simultaneous conjugation of the arguments. -/
theorem conjPoly_scalePoly (u : (Matrix ι ι K)ˣ) (l : K) (p : MvPolynomial (J × ι × ι) K) :
    conjPoly u (scalePoly l p) = scalePoly l (conjPoly u p) := by
  have e : (conjPoly u).comp (scalePoly l) = (scalePoly (σ := J × ι × ι) l).comp (conjPoly u) := by
    refine MvPolynomial.algHom_ext fun s => ?_
    obtain ⟨j, i, k⟩ := s
    simp only [AlgHom.comp_apply, scalePoly, MvPolynomial.aeval_X, map_mul, conjPoly_X,
      conjPoly_C, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  exact AlgHom.congr_fun e p

end Conj

variable {K Γ₀ J : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀] [Fintype J]
  {v : AddValuation K Γ₀} {n h : ℕ}
  {Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h) K)}

/-- The perturbing blocks with `b` replaced by `λ b`. -/
noncomputable def scaleBlk (l : K)
    (Bp : Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h) K)) :
    Fin n → Fin n → Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h) K) :=
  fun r c => (Bp r c).map (scalePoly l)

/-- The scaled blocks are integral. -/
theorem scaleBlk_int {l : K} (hl : 0 ≤ v l) (hBi : ∀ r c a b, 0 ≤ gaussVal v (Bp r c a b))
    (r c : Fin n) (a b : Fin h) : 0 ≤ gaussVal v (scaleBlk l Bp r c a b) :=
  gaussVal_scalePoly_nonneg hl (hBi r c a b)

omit [Fintype J] in
/-- The scaled blocks have constant term `I_h`. -/
theorem scaleBlk_const (l : K) (hB0 : ∀ r c, (Bp r c).map (fun p => p.coeff 0) = 1)
    (r c : Fin n) : (scaleBlk l Bp r c).map (fun p => p.coeff 0) = 1 := by
  rw [← hB0 r c]
  ext a b
  simp only [scaleBlk, Matrix.map_apply, scalePoly_coeff_zero]

omit [Fintype J] in
/-- The scaled blocks are conjugated with their arguments. -/
theorem scaleBlk_conj (l : K)
    (hBc : ∀ (u : (Matrix (Fin h) (Fin h) K)ˣ) r c, (Bp r c).map (conjPoly u) =
      (u : Matrix (Fin h) (Fin h) K).map MvPolynomial.C * Bp r c *
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C)
    (u : (Matrix (Fin h) (Fin h) K)ˣ) (r c : Fin n) :
    (scaleBlk l Bp r c).map (conjPoly u) =
      (u : Matrix (Fin h) (Fin h) K).map MvPolynomial.C * scaleBlk l Bp r c *
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C := by
  have hC : ∀ M : Matrix (Fin h) (Fin h) K,
      (M.map MvPolynomial.C).map (scalePoly (σ := J × Fin h × Fin h) l) = M.map MvPolynomial.C := by
    intro M
    refine Matrix.ext fun a b => ?_
    simp [scalePoly]
  have e : (scaleBlk l Bp r c).map (conjPoly u) =
      ((Bp r c).map (conjPoly u)).map (scalePoly l) := by
    refine Matrix.ext fun a b => ?_
    simp only [scaleBlk, Matrix.map_apply]
    exact conjPoly_scalePoly u l _
  have hm : ∀ X Y : Matrix (Fin h) (Fin h) (MvPolynomial (J × Fin h × Fin h) K),
      (X * Y).map (scalePoly l) = X.map (scalePoly l) * Y.map (scalePoly l) := fun X Y => by
    simpa only [AlgHom.mapMatrix_apply] using map_mul (scalePoly l).mapMatrix X Y
  rw [e, hBc, hm, hm, hC, hC]
  rfl

end Counting
