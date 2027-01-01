module

public import SchubertCounting.Paper.CountingFormulaSetup
public import SchubertCounting.Paper.CountingDifferentialMixed

/-!
# The local solutions at a valued target

`LocalTangentIso a a' z` is the interface used in the proof of independence at every solution: at
every chart solution `q = (x, y)` of (2.7) at a valued target `g` over `𝔽 = IterPuiseux N` (values
linearly independent over `ℚ` and strictly Monge (2.46)), the solution lies in the three charts
(a point `p` of `ChartPoint` with blocks of size `h = 1`: the factorization (4.3) and the chart
of `H` with nonzero parameters `ζ`, so that `v = w₀a' ≤ a`), and at `p` the tangent map
`(v₁, v₂) ↦ v₁ - g_* v₂` and its upper analogue are isomorphisms (`PairTangentIso`,
`UpperTangentIso`), and the chart of `F` covers the intersection of its two orbit tangents
(`ChartTangentCover`, the tangent form of the chart). Scalars are `1 × 1` blocks via
`Matrix.scalar (Fin 1)`. Here `a = w₀u`, `a' = w₀v`, `z = w₀w`.

`LocalTangentIsoAt m a a' z` is the same statement over `IterPuiseux m` for any number `m` of
variables (values `ω ∈ ℚ^m`); `LocalTangentIso` is the case `m = N`.
-/

@[expose] public section

namespace Counting

open SeriesFields Matrix BruhatIntervals BruhatIntervals.TypeA

variable {n : ℕ}

/-- **Interface: the local solutions at a valued target.** At every chart solution `q = (x, y)` at
a valued target `g` with independent strictly Monge values, `v = w₀a'` lies below `a`, and there
is a point of the three charts (blocks of size `1`) with target `g` and chart parameters `x`, `y`,
at which the tangent map `(v₁, v₂) ↦ v₁ - g_* v₂` and its upper analogue are isomorphisms and the
tangent form of the chart of `F` holds. -/
def LocalTangentIso (a a' z : Equiv.Perm (Fin n)) : Prop :=
  ∀ ω : LowerPos n → Fin (numLower n) → ℚ, LinearIndependent ℚ ω → IsStrictMonge ω →
    ∀ T, IsValuedTarget ω T → ∀ q, ChartSolution a a' z T q →
      (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a ∧
      ∃ p : ChartPoint (IterPuiseux (numLower n)) n 1 a a' z,
        p.T = T.map (Matrix.scalar (Fin 1)) ∧
        (∀ j, j < paramCount a z → p.x j = Matrix.scalar (Fin 1) (xPart (paramCount a z) q j)) ∧
        (∀ j, j < paramCount a' z →
          p.y j = Matrix.scalar (Fin 1) (yPart (paramCount a z) q j)) ∧
        PairTangentIso p ∧ UpperTangentIso p ∧ ChartTangentCover p

/-- **The local solutions at a valued target, in `m` variables**: `LocalTangentIso` over
`𝔽 = IterPuiseux m`, for values `ω ∈ ℚ^m` independent over `ℚ` and strictly Monge. -/
def LocalTangentIsoAt (m : ℕ) (a a' z : Equiv.Perm (Fin n)) : Prop :=
  ∀ ω : LowerPos n → Fin m → ℚ, LinearIndependent ℚ ω → IsStrictMonge ω →
    ∀ T, IsValuedTarget ω T → ∀ q, ChartSolution a a' z T q →
      (permutationCoxeterSystem n).BruhatLE (Fin.revPerm * a') a ∧
      ∃ p : ChartPoint (IterPuiseux m) n 1 a a' z,
        p.T = T.map (Matrix.scalar (Fin 1)) ∧
        (∀ j, j < paramCount a z → p.x j = Matrix.scalar (Fin 1) (xPart (paramCount a z) q j)) ∧
        (∀ j, j < paramCount a' z →
          p.y j = Matrix.scalar (Fin 1) (yPart (paramCount a z) q j)) ∧
        PairTangentIso p ∧ UpperTangentIso p ∧ ChartTangentCover p

end Counting
