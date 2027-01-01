module

public import SchubertCounting.Paper.CountingVectorsObjective

/-!
# The unique maximizer of the minimum of the objective

If `z ∈ 𝒵_L` for a consistent label `L` (at the weights (6.18)), then the minimum over `𝓟` of the
objective, as a function of the cost column, has a unique maximizer, namely `W*` for `L`: the
minimum of the objective over `𝓟` at `W*` exceeds its minimum at every other cost column. Proof: the
average of the objectives at the vertex points with the positive weights does not depend on `a`
(`sum_weight_vecObj`); at `W*` every vertex point attains the minimum; and equality at another `a`
would force `α_e a = α_e W*` for all `e ∉ J`, hence `a = W*` since `𝓔` is nonsingular. -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {L : Label n (numParams a a' z)}

/-- **The average of the objectives at the vertex points** with the weights does not
depend on the cost column: the coefficient of `a` cancels. -/
theorem sum_weight_vecObj (hL : L.IsLabel z) {v : Fin (numParams a a' z) → ℤ}
    {w : Option (Fin (numParams a a' z)) → ℚ} (hw1 : ∑ o, w o = 1)
    (hwv : ∀ j, (v j : ℚ) / (numParams a a' z + 1) =
      ∑ o, w o * simplexVertex L.exponentMatrix (baseExp a a' z stdWeight L) o j)
    (A : Fin (numParams a a' z) → ℝ) :
    ∑ o, (w o : ℝ) * vecObj v A (toReal (simplexPoint hL o)) =
      -∑ o, (w o : ℝ) * ∑ e, ((simplexPoint hL o).2 e : ℝ) * (commonCost n e : ℝ) := by
  have hwv' : ∀ j, (v j : ℝ) / (numParams a a' z + 1) =
      ∑ o, (w o : ℝ) * ((simplexPoint hL o).1 j : ℝ) := fun j => by
    have h := congrArg (Rat.cast : ℚ → ℝ) (hwv j)
    simp_rw [← simplexPoint_fst hL] at h
    push_cast at h
    exact h
  have hw1' : ∑ o, (w o : ℝ) = 1 := by exact_mod_cast hw1
  have hX : ∑ o, (w o : ℝ) * ∑ i, ((simplexPoint hL o).1 i : ℝ) * A i =
      ∑ i, (v i : ℝ) * A i / (numParams a a' z + 1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ o, (w o : ℝ) * (((simplexPoint hL o).1 i : ℝ) * A i)
        = (∑ o, (w o : ℝ) * ((simplexPoint hL o).1 i : ℝ)) * A i := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun o _ => by ring
      _ = (v i : ℝ) * A i / (numParams a a' z + 1) := by rw [← hwv' i]; ring
  simp only [vecObj, vecLin, toReal, LinearMap.coe_mk, AddHom.coe_mk, mul_sub,
    Finset.sum_sub_distrib]
  rw [hX, ← Finset.sum_mul, hw1']
  ring

end Counting
