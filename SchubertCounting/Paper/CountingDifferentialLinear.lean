module

public import SchubertCounting.Paper.CountingDifferentialPoint

/-!
# The linearized equations at a tangent vector (the differential identity)

For a tangent vector `(δg, ξ)` at a point of the three charts (`IsTangentAt`), the charts move by
the chart differentials (`IsTangentAt.chart_x` …), and the `ε`-parts of the pair (2.7) and
of the third flag give the linearized incidence equations used in the proof:

* `IsTangentAt.pair_eps`: `δg Y P + g δ(Y P) = δ(X P) b + X P δb` with `δb` upper.

Here `δ(X P)` is `chartDiff` of the chart of `F` in the directions `ξ_x`, and likewise for
`Y` and `Z`.
-/

@[expose] public section

namespace Counting

open Matrix DualNumber BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ} {a a' z : Equiv.Perm (Fin n)}

/-- A chart point over `R[ε]` whose parameters are `(1 + ε ξ) q` up to the chart length has the
chart matrix of `varyParams q ξ`. -/
theorem chartMatrix_congr_vary (a z : Equiv.Perm (Fin n))
    (q' : ℕ → Matrix (Fin h) (Fin h) (DualNumber R)) (q ξ : ℕ → Matrix (Fin h) (Fin h) R)
    (hq : ∀ k, k < paramCount a z → q' k = varyParams q ξ k) :
    chartMatrix a z q' = factorProd (insertionWord a) (scanChoices a z) (varyParams q ξ) :=
  factorProd_congr _ _ fun j hj => hq j (by rwa [omitCount_chart] at hj)

section Tangent

variable {p : ChartPoint R n h a a' z} {δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
  {ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R}

/-- The ε-part of an upper matrix over `R[ε]` is upper. -/
theorem IsUpper.epsMat {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))}
    (hM : IsUpper M) : IsUpper (epsMat M) := fun r c hrc => by
  change epsBlk (M r c) = 0
  rw [hM r c hrc, epsBlk_zero]

/-- The ε-part of an upper unitriangular matrix over `R[ε]` is strictly upper. -/
theorem IsUpperUni.epsMat {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (DualNumber R))}
    (hM : IsUpperUni M) : IsUpper (epsMat M) ∧ ∀ k, epsMat M k k = 0 :=
  ⟨hM.1.epsMat, fun k => by
    change epsBlk (M k k) = 0
    rw [hM.2 k, epsBlk_one]⟩

/-- At a tangent vector the chart of `F` is the varied chart. -/
theorem IsTangentAt.chart_x (p' : ChartPoint (DualNumber R) n h a a' z)
    (hξ : ∀ i, p'.outBlocks i =
      (1 + (ε : DualNumber R) • liftBlk (ξ i)) * liftBlk (p.outBlocks i)) :
    chartMatrix a z p'.x =
      factorProd (insertionWord a) (scanChoices a z) (varyParams p.x (outX ξ)) := by
  refine chartMatrix_congr_vary a z _ _ _ fun k hk => ?_
  have e := hξ (xIdx k hk)
  simp only [ChartPoint.outBlocks, outList_xIdx] at e
  rw [e]
  simp only [varyParams, outX, hk, ↓reduceDIte]

/-- At a tangent vector the chart of `G` is the varied chart. -/
theorem IsTangentAt.chart_y (p' : ChartPoint (DualNumber R) n h a a' z)
    (hξ : ∀ i, p'.outBlocks i =
      (1 + (ε : DualNumber R) • liftBlk (ξ i)) * liftBlk (p.outBlocks i)) :
    chartMatrix a' z p'.y =
      factorProd (insertionWord a') (scanChoices a' z) (varyParams p.y (outY ξ)) := by
  refine chartMatrix_congr_vary a' z _ _ _ fun k hk => ?_
  have e := hξ (yIdx k hk)
  simp only [ChartPoint.outBlocks, outList_yIdx] at e
  rw [e]
  simp only [varyParams, outY, hk, ↓reduceDIte]

/-- At a tangent vector the chart of `H` is the varied chart. -/
theorem IsTangentAt.chart_ζ (p' : ChartPoint (DualNumber R) n h a a' z)
    (hξ : ∀ i, p'.outBlocks i =
      (1 + (ε : DualNumber R) • liftBlk (ξ i)) * liftBlk (p.outBlocks i)) :
    chartMatrix a (Fin.revPerm * a') p'.ζ = factorProd (insertionWord a)
      (scanChoices a (Fin.revPerm * a')) (varyParams p.ζ (outZ ξ)) := by
  refine chartMatrix_congr_vary a _ _ _ _ fun k hk => ?_
  have e := hξ (zIdx (z := z) k hk)
  simp only [ChartPoint.outBlocks, outList_zIdx] at e
  rw [e]
  simp only [varyParams, outZ, hk, ↓reduceDIte]

/-- **The linearized pair (2.7)** at a tangent vector:
`δg Y P + g δ(Y P) = δ(X P) b + X P δb` with `δb` upper. -/
theorem IsTangentAt.pair_eps (hp : IsTangentAt p δT ξ) :
    ∃ δb, IsUpper δb ∧
      δT * chartMatrix a' z p.y +
          p.T * chartDiff (insertionWord a') (scanChoices a' z) p.y (outY ξ) =
        chartDiff (insertionWord a) (scanChoices a z) p.x (outX ξ) * p.b +
          chartMatrix a z p.x * δb := by
  obtain ⟨p', hT, hδT, -, -, -, hb, -, hξ⟩ := hp
  refine ⟨epsMat p'.b, p'.borel_b.1.epsMat, ?_⟩
  have e := congrArg epsMat p'.pair
  rw [epsMat_mul, epsMat_mul, IsTangentAt.chart_x p' hξ, IsTangentAt.chart_y p' hξ,
    epsMat_factorProd, epsMat_factorProd, fstMat_factorProd, fstMat_factorProd, hT, hδT,
    hb] at e
  rw [add_comm (chartDiff _ _ _ _ * _)]
  exact (add_comm _ _).trans e

end Tangent

end Counting
