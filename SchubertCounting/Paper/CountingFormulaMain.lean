module

public import SchubertCounting.Paper.CountingFormula
public import SchubertCounting.Paper.CountingGenericCount
public import SchubertCounting.Paper.CountingLocalTangent
public import SchubertCounting.Paper.CountingIndependence
public import SchubertCounting.Paper.CountingSpanFormulaReal

/-!
# Theorem 1.5

For a balanced triple `(u, v; w)` with `u ≤ w` and `v ≤ w`, and every linearly independent
strictly Monge choice of values `ω`, the Schubert coefficient is
`c^w_{u,v} = ∑_{consistent labels} |det 𝓔|` (1.6). Here `a = w₀u`, `a' = w₀v`, `z = w₀w`.
* `schubertCoefficient_eq_formulaSum`: the real-valued generic-fiber proof of Theorem 1.5.
* `schubertCoefficient_eq_formulaSum_std`: Theorem 1.5 for the values (6.18).
-/

@[expose] public section

namespace Counting

open BruhatIntervals.TypeA SchubertIntersections

variable {n : ℕ}

/-- **Theorem 1.5.** For a balanced triple `(u, v; w)` with `u ≤ w` and `v ≤ w`, and every
choice of values `ω` that is linearly independent over `ℚ` and strictly Monge (2.46),
`c^w_{u,v} = ∑ |det 𝓔|` over the consistent labels (1.6). -/
theorem schubertCoefficient_eq_formulaSum (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w)
    (ω : LowerPos n → Fin (numLower n) → ℚ) (hω : LinearIndependent ℚ ω)
    (hM : IsStrictMonge ω) :
    schubertCoefficient u v w =
      formulaSum (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) ω :=
  schubertCoefficient_eq_formulaSum_real u v w hbal hu hv ω hω hM

/-- **Theorem 1.5 for the values (6.18).** -/
theorem schubertCoefficient_eq_formulaSum_std (u v w : Equiv.Perm (Fin n))
    (hbal : (permutationCoxeterSystem n).length w =
      (permutationCoxeterSystem n).length u + (permutationCoxeterSystem n).length v)
    (hu : (permutationCoxeterSystem n).BruhatLE u w)
    (hv : (permutationCoxeterSystem n).BruhatLE v w) :
    schubertCoefficient u v w =
      formulaSum (Fin.revPerm * u) (Fin.revPerm * v) (Fin.revPerm * w) stdWeight :=
  schubertCoefficient_eq_formulaSum u v w hbal hu hv _ linearIndependent_stdWeight
    isStrictMonge_stdWeight

end Counting
