module

public import SchubertCounting.Paper.CountingPerturbThirdFlagFamily
public import SchubertCounting.Paper.CountingPerturbCriticalReduce

/-! # The third chart for fixed flags from the reduction of the scaled prefix fractions

The integrality of the third chart for fixed flags has three parts: the critical scale, the
traces of logarithmic variations, and the comparison of representatives. The last two show that
after `b ↦ λ b` with `ν λ > 0`, once all prefix fractions `f_{ℓ,I}` are integral, they all reduce
to one (`ScaledPrefixUnit`). With the critical scale this gives the hypothesis of the bound on the
prefix fractions that all `f_{ℓ,I}` have integral Taylor coefficients (`prefixFrac_mem_of_unit`),
and that bound gives the integrality of every block of the third chart;
past the number of parameters of the chart the block is `0`.
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux Matrix MvPowerSeries BruhatIntervals BruhatIntervals.TypeA

variable {n b : ℕ} {a a' z : Equiv.Perm (Fin n)} {h : ℕ}

variable (a a' z h) in
/-- **The reduction of the scaled prefix fractions** (the traces of logarithmic variations and
the comparison of representatives): for every `λ` of positive value, if all prefix fractions
`f_{ℓ,I}` of the family `g(λ b)` have integral Taylor coefficients, then they all reduce to one. -/
def ScaledPrefixUnit (L : Label n (numParams a a' z))
    (q : Fin (numParams a a' z) → IterPuiseux b) (t : AllowedPos z → IterPuiseux b) : Prop :=
  ∀ l : IterPuiseux b, 0 < val b l →
    (∀ ℓ (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n),
      constantCoeff (prefixDet (reprH (pertTarget (centerTarget a a' z L q t)
        (coeBlk (scaleBlk l (famPoly a a' z h L q t)))) ((firstRep a a' z q).map scalarBlk))
          hℓ I) ≠ 0 →
      prefixFrac (pertTarget (centerTarget a a' z L q t)
        (coeBlk (scaleBlk l (famPoly a a' z h L q t)))) (firstRep a a' z q) hℓ I ∈
          intSeries (val b) (AllowedPos z × Fin h × Fin h)) →
    ∀ ℓ (hℓ : ℓ ≤ n) (I : Fin ℓ → Fin n),
      constantCoeff (prefixDet (reprH (pertTarget (centerTarget a a' z L q t)
        (coeBlk (scaleBlk l (famPoly a a' z h L q t)))) ((firstRep a a' z q).map scalarBlk))
          hℓ I) ≠ 0 →
      IsPosSeries (val b) (prefixFrac (pertTarget (centerTarget a a' z L q t)
        (coeBlk (scaleBlk l (famPoly a a' z h L q t)))) (firstRep a a' z q) hℓ I - 1)

variable {ω : LowerPos n → Fin b → ℚ} {L : Label n (numParams a a' z)}
  {q : Fin (numParams a a' z) → IterPuiseux b} {t : AllowedPos z → IterPuiseux b}

end Counting
