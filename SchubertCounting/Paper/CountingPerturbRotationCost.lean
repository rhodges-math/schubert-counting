import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# The rotation values of the rotated target are strictly Monge

The combinatorial part of the values of the rotated target. With values `ω_{ij}` of the lower
target (indices zero-based here, the position `(i, j)` counted from `1` being `(i - 1, j - 1)`),
the rotated target `R(g) = P_{w₀} U⁻¹ P_{w₀} D_g` has at position `(n - 1 - r, n - 1 - s)`,
`r ≤ s`, the rotation value
`ρ_rs = ω_{n-1-s, n-1-s} + Σ_{r ≤ k < s} (ω_{k, k-r} − ω_{k+1, k-r})` (`rotVal`).
* `rotVal_adjacent`: the adjacent differences are positive, by (2.46) for `ω`;
* `rotVal_monge`: summing over an adjacent subdivision gives (2.46) for `ρ` on every available
  rectangle, `ρ_{r₁s₁} + ρ_{r₂s₂} < ρ_{r₁s₂} + ρ_{r₂s₁}` for `r₂ < r₁ ≤ s₂ < s₁ < n`, which is
  (2.46) at the reversed positions;
* `rotVal_diag`, `rotVal_vertical`: the diagonal values and every vertical difference of `ω`
  are recovered from `ρ` (the transformation `ω ↦ ρ` is invertible over the integers).

`ω` is a function of two natural numbers with values in an ordered additive group (for the
paper, `Lex (Fin N → ℚ)`); (2.46) is the hypothesis `StrictMongeNat n ω`.
-/

namespace Counting

open Finset

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

/-- (2.46) for values indexed by natural numbers below `n`. -/
def StrictMongeNat (n : ℕ) (ω : ℕ → ℕ → V) : Prop :=
  ∀ i j k l : ℕ, j < l → l ≤ i → i < k → k < n → ω i j + ω k l < ω i l + ω k j

/-- **The rotation values of the rotated target.** -/
def rotVal (n : ℕ) (ω : ℕ → ℕ → V) (r s : ℕ) : V :=
  ω (n - 1 - s) (n - 1 - s) + ∑ k ∈ Ico r s, (ω k (k - r) - ω (k + 1) (k - r))

omit [LinearOrder V] [IsOrderedAddMonoid V] in
/-- One more step of a row of the rotation values. -/
theorem rotVal_succ (n : ℕ) (ω : ℕ → ℕ → V) {r s : ℕ} (hrs : r ≤ s) :
    rotVal n ω r (s + 1) - rotVal n ω r s =
      ω (n - 1 - (s + 1)) (n - 1 - (s + 1)) - ω (n - 1 - s) (n - 1 - s) +
        (ω s (s - r) - ω (s + 1) (s - r)) := by
  rw [rotVal, rotVal, sum_Ico_succ_top hrs]
  abel

/-- **The adjacent differences of the rotation values are positive.** -/
theorem rotVal_adjacent {n : ℕ} {ω : ℕ → ℕ → V} (hω : StrictMongeNat n ω) {r s : ℕ}
    (hrs : r + 1 ≤ s) (hs : s + 1 < n) :
    0 < rotVal n ω r (s + 1) + rotVal n ω (r + 1) s - rotVal n ω (r + 1) (s + 1) -
      rotVal n ω r s := by
  have e : rotVal n ω r (s + 1) + rotVal n ω (r + 1) s - rotVal n ω (r + 1) (s + 1) -
      rotVal n ω r s = (rotVal n ω r (s + 1) - rotVal n ω r s) -
        (rotVal n ω (r + 1) (s + 1) - rotVal n ω (r + 1) s) := by abel
  rw [e, rotVal_succ n ω (by omega), rotVal_succ n ω hrs]
  have hm := hω s (s - (r + 1)) (s + 1) (s - r) (by omega) (by omega) (by omega) hs
  rw [sub_pos]
  have key : ω s (s - (r + 1)) - ω (s + 1) (s - (r + 1)) < ω s (s - r) - ω (s + 1) (s - r) := by
    rw [sub_lt_sub_iff]
    exact hm
  exact add_lt_add_right key _

/-- Adjacent differences summed along a row of rectangles. -/
theorem rotVal_monge_col {n : ℕ} {ω : ℕ → ℕ → V} (hω : StrictMongeNat n ω) {a s₂ : ℕ}
    (ha : a + 1 ≤ s₂) : ∀ t : ℕ, s₂ + 1 + t < n →
    0 < rotVal n ω a (s₂ + 1 + t) + rotVal n ω (a + 1) s₂ - rotVal n ω (a + 1) (s₂ + 1 + t) -
      rotVal n ω a s₂
  | 0, h => by simpa using rotVal_adjacent hω ha (by omega)
  | t + 1, h => by
    have ih := rotVal_monge_col hω ha t (by omega)
    have adj := rotVal_adjacent hω (r := a) (s := s₂ + 1 + t) (by omega) (by omega)
    have e : rotVal n ω a (s₂ + 1 + (t + 1)) + rotVal n ω (a + 1) s₂ -
        rotVal n ω (a + 1) (s₂ + 1 + (t + 1)) - rotVal n ω a s₂ =
        (rotVal n ω a (s₂ + 1 + t + 1) + rotVal n ω (a + 1) (s₂ + 1 + t) -
          rotVal n ω (a + 1) (s₂ + 1 + t + 1) - rotVal n ω a (s₂ + 1 + t)) +
        (rotVal n ω a (s₂ + 1 + t) + rotVal n ω (a + 1) s₂ - rotVal n ω (a + 1) (s₂ + 1 + t) -
          rotVal n ω a s₂) := by
      rw [show s₂ + 1 + (t + 1) = s₂ + 1 + t + 1 by omega]; abel
    rw [e]
    exact add_pos adj ih

/-- **(2.46) for the rotated values**: `ρ_{r₁s₁} + ρ_{r₂s₂} < ρ_{r₁s₂} + ρ_{r₂s₁}` whenever
`r₂ < r₁ ≤ s₂ < s₁ < n`. At the positions `(n-1-r, n-1-s)` of `R(g)` this is (2.46). -/
theorem rotVal_monge {n : ℕ} {ω : ℕ → ℕ → V} (hω : StrictMongeNat n ω) {r₁ r₂ s₁ s₂ : ℕ}
    (h₁ : r₂ < r₁) (h₂ : r₁ ≤ s₂) (h₃ : s₂ < s₁) (h₄ : s₁ < n) :
    rotVal n ω r₁ s₁ + rotVal n ω r₂ s₂ < rotVal n ω r₁ s₂ + rotVal n ω r₂ s₁ := by
  obtain ⟨t, rfl⟩ : ∃ t, s₁ = s₂ + 1 + t := ⟨s₁ - s₂ - 1, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, r₁ = r₂ + 1 + u := ⟨r₁ - r₂ - 1, by omega⟩
  rw [← sub_pos]
  clear h₁ h₃
  induction u with
  | zero =>
    have := rotVal_monge_col hω (a := r₂) (s₂ := s₂) (by omega) t h₄
    have e : rotVal n ω (r₂ + 1 + 0) s₂ + rotVal n ω r₂ (s₂ + 1 + t) -
        (rotVal n ω (r₂ + 1 + 0) (s₂ + 1 + t) + rotVal n ω r₂ s₂) =
        rotVal n ω r₂ (s₂ + 1 + t) + rotVal n ω (r₂ + 1) s₂ -
          rotVal n ω (r₂ + 1) (s₂ + 1 + t) - rotVal n ω r₂ s₂ := by
      rw [add_zero]; abel
    rw [e]; exact this
  | succ u ih =>
    have ih' := ih (by omega)
    have col := rotVal_monge_col hω (a := r₂ + 1 + u) (s₂ := s₂) (by omega) t h₄
    have e : rotVal n ω (r₂ + 1 + (u + 1)) s₂ + rotVal n ω r₂ (s₂ + 1 + t) -
        (rotVal n ω (r₂ + 1 + (u + 1)) (s₂ + 1 + t) + rotVal n ω r₂ s₂) =
        (rotVal n ω (r₂ + 1 + u) s₂ + rotVal n ω r₂ (s₂ + 1 + t) -
          (rotVal n ω (r₂ + 1 + u) (s₂ + 1 + t) + rotVal n ω r₂ s₂)) +
        (rotVal n ω (r₂ + 1 + u) (s₂ + 1 + t) + rotVal n ω (r₂ + 1 + u + 1) s₂ -
          rotVal n ω (r₂ + 1 + u + 1) (s₂ + 1 + t) - rotVal n ω (r₂ + 1 + u) s₂) := by
      rw [show r₂ + 1 + (u + 1) = r₂ + 1 + u + 1 by omega]; abel
    rw [e]
    exact add_pos ih' col

omit [LinearOrder V] [IsOrderedAddMonoid V] in
/-- The diagonal values are recovered from the rotation values. -/
theorem rotVal_diag (n : ℕ) (ω : ℕ → ℕ → V) (s : ℕ) :
    rotVal n ω s s = ω (n - 1 - s) (n - 1 - s) := by
  simp [rotVal]

omit [LinearOrder V] [IsOrderedAddMonoid V] in
/-- **Every vertical difference is recovered from the rotation values**: for `j ≤ k`,
`ω_{k,j} − ω_{k+1,j} = (ρ_{k-j,k+1} − ρ_{k-j,k}) − (ρ_{k+1,k+1} − ρ_{k,k})`. -/
theorem rotVal_vertical (n : ℕ) (ω : ℕ → ℕ → V) {j k : ℕ} (hjk : j ≤ k) :
    ω k j - ω (k + 1) j = (rotVal n ω (k - j) (k + 1) - rotVal n ω (k - j) k) -
      (rotVal n ω (k + 1) (k + 1) - rotVal n ω k k) := by
  rw [rotVal_succ n ω (Nat.sub_le k j), rotVal_diag, rotVal_diag,
    show k - (k - j) = j by omega]
  abel

end Counting
