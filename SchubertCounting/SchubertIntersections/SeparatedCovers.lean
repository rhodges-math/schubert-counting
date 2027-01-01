module

public import SchubertCounting.SchubertIntersections.MonkBruhat

/-! # The possible covers at separated simple cuts

Intervening positions with intervening values obstruct a cover. If a permutation
fixes the suffix starting at the cut, this obstruction leaves only its simple swap.
-/

@[expose] public section

namespace SchubertIntersections

open Schubert Schubert.FinPermutation

private theorem length_lt_mul_swap_of_ascent {n : ℕ} (x : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p < q) (hascent : x p < x q) :
    length x < length (x * Equiv.swap p q) := by
  have hdesc : (x * Equiv.swap p q) q ≤ (x * Equiv.swap p q) p := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      using hascent.le
  have hbruhat := monkSwap_bruhatLE_of_descent (x * Equiv.swap p q) p q hpq hdesc
  rw [Equiv.mul_swap_mul_self] at hbruhat
  have hle := length_le_of_strongBruhatLE hbruhat
  apply lt_of_le_of_ne hle
  intro h
  have heq := eq_of_strongBruhatLE_of_length_eq hbruhat h
  have hval := congrArg (fun w : Equiv.Perm (Fin n) => w p) heq
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hval
  exact hascent.ne hval

/-- Three strictly ascending swaps obstruct a length-one cover across an intervening value. -/
theorem _root_.Schubert.FinPermutation.MonkStep.no_intermediate
    {n : ℕ} {cut : Fin (n - 1)} {x : Equiv.Perm (Fin n)}
    {edge : Fin n × Fin n} (h : MonkStep cut x edge) (r : Fin n)
    (hpr : edge.1 < r) (hrq : r < edge.2)
    (hvalues₁ : x edge.1 < x r) (hvalues₂ : x r < x edge.2) : False := by
  let p := edge.1
  let q := edge.2
  let y := x * Equiv.swap p r
  let z := y * Equiv.swap r q
  have hfirst : length x < length y := length_lt_mul_swap_of_ascent x p r hpr hvalues₁
  have hprq : Equiv.swap p r q = q :=
    Equiv.swap_apply_of_ne_of_ne (hpr.trans hrq).ne.symm hrq.ne.symm
  have hrqp : Equiv.swap r q p = p :=
    Equiv.swap_apply_of_ne_of_ne hpr.ne (hpr.trans hrq).ne
  have hy : y r < y q := by
    simp only [y, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hprq]
    exact hvalues₁.trans hvalues₂
  have hsecond : length y < length z := length_lt_mul_swap_of_ascent y r q hrq hy
  have hz : z p < z r := by
    simp only [z, y, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hrqp, hprq]
    exact hvalues₂
  have hthird := length_lt_mul_swap_of_ascent z p r hpr hz
  have hswap : Equiv.swap p r * Equiv.swap r q * Equiv.swap p r = Equiv.swap p q := by
    calc
      _ = Equiv.swap r p * Equiv.swap q r * Equiv.swap r p := by
        rw [Equiv.swap_comm r p, Equiv.swap_comm q r]
      _ = _ := Equiv.swap_mul_swap_mul_swap hrq.ne.symm (hpr.trans hrq).ne.symm
  have hfinal : z * Equiv.swap p r = x * Equiv.swap p q := by
    change x * Equiv.swap p r * Equiv.swap r q * Equiv.swap p r = _
    rw [mul_assoc x, mul_assoc x, hswap]
  rw [hfinal] at hthird
  have hcover := h.2.2.2
  change length (x * Equiv.swap p q) = length x + 1 at hcover
  omega

end SchubertIntersections
