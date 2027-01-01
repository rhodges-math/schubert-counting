module

public import SchubertCounting.Paper.CountingDifferentialPair

/-!
# Chart variations in the upper orbit (the differential identity)

A chart `X(q) P_z` with invertible parameters lies in `B⁺ P_a B⁺` over every ring of blocks
(`inUpperOrbit_chartMatrix`). Over the dual numbers this makes every chart variation an upper
orbit tangent: `δ(X P_z) = N X P_z + X P_z β` with `N, β` upper (`chartDiff_upper`). Together
with `chartDiff_lower` this is the tangency of the chart to both orbits through its flag.
-/

@[expose] public section

namespace Counting

open Matrix DualNumber BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- Parameters moved in right logarithmic directions stay invertible. -/
theorem isUnit_varyParams {q : ℕ → Matrix (Fin h) (Fin h) R} (hq : ∀ k, IsUnit (q k))
    (ξ : ℕ → Matrix (Fin h) (Fin h) R) (k : ℕ) : IsUnit (varyParams q ξ k) := by
  refine IsUnit.mul ?_ ((hq k).map (algebraMap R (DualNumber R)).mapMatrix)
  have e : (1 + (ε : DualNumber R) • liftBlk (ξ k)) * (1 - (ε : DualNumber R) • liftBlk (ξ k)) =
      1 := by
    have hsq : ((ε : DualNumber R) • liftBlk (ξ k)) * ((ε : DualNumber R) • liftBlk (ξ k)) = 0 := by
      ext i j : 1
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun m _ => by rw [mul_mul_mul_comm, eps_mul_eps, zero_mul]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hsq, sub_zero, sub_add_cancel]
  exact ⟨⟨_, _, e, mul_eq_one_comm.mp e⟩, rfl⟩

/-- The value at `ε = 0` of a matrix in `B⁺` over `R[ε]` lies in `B⁺`. -/
theorem InUpperBorel.fstMat {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))}
    (hM : InUpperBorel M) : InUpperBorel (fstMat M) := by
  refine ⟨fun r c hrc => ?_, fun k => ?_⟩
  · change fstBlk (M r c) = 0
    rw [hM.1 r c hrc, fstBlk_zero]
  · obtain ⟨u, hu⟩ := hM.2 k
    change IsUnit (fstBlk (M k k))
    have e : fstBlk (M k k) * fstBlk (u⁻¹ : (Matrix (Fin h) (Fin h) (DualNumber R))ˣ) = 1 := by
      rw [← fstBlk_mul, ← hu, Units.mul_inv, fstBlk_one]
    exact ⟨⟨_, _, e, mul_eq_one_comm.mp e⟩, rfl⟩

/-- **Chart variations are upper orbit tangents**: for invertible parameters,
`δ(X P_z) = N X P_z + X P_z β` with `N, β` upper. -/
theorem chartDiff_upper (a z : Equiv.Perm (Fin n)) {q : ℕ → Matrix (Fin h) (Fin h) R}
    (hq : ∀ k, IsUnit (q k)) (ξ : ℕ → Matrix (Fin h) (Fin h) R) :
    ∃ N β : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R), IsUpper N ∧ IsUpper β ∧
      chartDiff (insertionWord a) (scanChoices a z) q ξ =
        N * chartMatrix a z q + chartMatrix a z q * β := by
  obtain ⟨b₁, b₂, h₁, h₂, e⟩ := inUpperOrbit_chartMatrix a z (isUnit_varyParams hq ξ)
  have ef : chartMatrix a z q = fstMat b₁ * permBlock a * fstMat b₂ := by
    have e0 : chartMatrix a z q = fstMat (chartMatrix a z (varyParams q ξ)) :=
      (fstMat_factorProd _ _ q ξ).symm
    rw [e0, e, fstMat_mul, fstMat_mul, fstMat_permBlock]
  obtain ⟨c₁, hc₁, hc₁f, -⟩ := h₁.fstMat.exists_inv
  obtain ⟨c₂, hc₂, -, hfc₂⟩ := h₂.fstMat.exists_inv
  refine ⟨epsMat b₁ * c₁, c₂ * epsMat b₂, h₁.1.epsMat.mul hc₁.1, hc₂.1.mul h₂.1.epsMat, ?_⟩
  rw [← epsMat_factorProd]
  change epsMat (chartMatrix a z (varyParams q ξ)) = _
  rw [e, ef, epsMat_mul, epsMat_mul, fstMat_mul, epsMat_permBlock, fstMat_permBlock,
    Matrix.mul_zero, zero_add, add_comm]
  congr 1
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc c₁, hc₁f, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fstMat b₂), hfc₂, Matrix.one_mul]

end Counting
