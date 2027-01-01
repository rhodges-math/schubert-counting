module

public import SchubertCounting.Paper.CountingFoldedSizes
public import Mathlib.Tactic.Ring

/-! # The parameters of Construction 7.36

For the size bound `s ≥ 1`, `m₀ = m` letters and `q = |K|`, the numerical choices of
Construction 7.36 are:

* `e = 2 m₀² s` (`foldedGap`);
* `b_r` the least power of two strictly greater than `s e` (`foldedCycle`);
* `b_c = b_r - e` (`foldedInputCount`) and `b_γ = (m₀ + 1) b_r + b_c` (`foldedStretchLimit`);
* `[F : K] = 2^j` for the shortest tower of quadratic extensions with `|F^×| = q^{[F:K]} - 1 > b_γ²`
  (`foldedWorkingDegree`);
* `d_z` the least power of two strictly greater than `s b_r` (`foldedOrbitCount`).

`uniParams_spec` records these characterizations.
-/

@[expose] public section

namespace Counting

private theorem uniLeast_pow {x j : ℕ} (h : x < 2 ^ j) : 2 ^ Nat.clog 2 (x + 1) ≤ 2 ^ j :=
  Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow h)

/-- **The parameters of Construction 7.36.** `e = 2 m₀² s`; `b_r` is the least power of two
greater than `s e`; `b_c = b_r - e`; `b_γ = (m₀ + 1) b_r + b_c`; `d_z` is the least power of two
greater than `s b_r`; and `[F : K] = foldedWorkingDegree q s m₀` is the least power of two `w`
with `q^w - 1 > b_γ²`, the degree of the shortest quadratic tower from `K` with `|F^×| > b_γ²`. -/
theorem uniParams_spec {q : ℕ} (hq : 1 < q) (s m : ℕ) :
    foldedGap s m = 2 * m ^ 2 * s ∧
      (foldedCycle s m = 2 ^ foldedCycleExponent s m ∧ s * foldedGap s m < foldedCycle s m ∧
        ∀ j, s * foldedGap s m < 2 ^ j → foldedCycle s m ≤ 2 ^ j) ∧
      foldedInputCount s m = foldedCycle s m - foldedGap s m ∧
      foldedStretchLimit s m = (m + 1) * foldedCycle s m + foldedInputCount s m ∧
      (foldedOrbitCount s m = 2 ^ foldedOrbitExponent s m ∧
        s * foldedCycle s m < foldedOrbitCount s m ∧
        ∀ j, s * foldedCycle s m < 2 ^ j → foldedOrbitCount s m ≤ 2 ^ j) ∧
      (foldedStretchLimit s m ^ 2 < q ^ foldedWorkingDegree q s m - 1 ∧
        ∀ j, foldedStretchLimit s m ^ 2 < q ^ 2 ^ j - 1 → foldedWorkingDegree q s m ≤ 2 ^ j) := by
  refine ⟨by unfold foldedGap; ring, ⟨rfl, foldedCycle_large s m, fun j hj => uniLeast_pow hj⟩,
    rfl, by unfold foldedStretchLimit; ring, ⟨rfl, foldedOrbit_large s m,
      fun j hj => uniLeast_pow hj⟩, ?_, fun j hj => ?_⟩
  · have h := foldedWorkingDegree_large hq s m
    omega
  · unfold foldedWorkingDegree
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.clog_le_of_le_pow
    apply Nat.clog_le_of_le_pow
    omega

end Counting
