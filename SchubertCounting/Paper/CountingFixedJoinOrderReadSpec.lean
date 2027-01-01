module

public import SchubertCounting.Paper.CountingFixedJoinOrderStep
public import SchubertCounting.Paper.CountingOrderDigitBound

/-! # Order readback from the normalized base of a group update -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {D : Type} [DivisionRing D] [DecidableEq D]
variable {t : Type*} {rows cols : t → Type*} {N M : ℕ}

variable (base : t) [Fintype (rows base)] [Fintype (cols base)]

/-- Given the exact raw congruence result and its base minimum, the computed
state holds the next exact order and every normalized table. -/
theorem orderGroupStep_spec (b : ℕ) (correction a' : ℤ) (hN : 3 * b < N) (hM : 3 * b + M ≤ N)
    (state : OrderDigitState D rows cols N)
    (update : (∀ p, Matrix (rows p × Fin N) (cols p) D) →
      (∀ p, Matrix (rows p × Fin N) (cols p) D))
    (A : ∀ p, Matrix (rows p) (cols p) (Laur D))
    (hresult : update state.table = fun p =>
      truncColumns N (piScale (2 * (b : ℤ) - state.order - correction) (A p)))
    (hδ : |a' - state.order - correction| ≤ b)
    (hfirst : ∃ i j, coeffL (A base i j) a' ≠ 0)
    (hzero : ∀ i j (e : ℤ), e < a' → coeffL (A base i j) e = 0) :
    ∃ next : OrderDigitState D rows cols M,
      orderGroupStep base b correction state (some update) = some next ∧ next.Represents a' A := by
  let z := 2 * (b : ℤ) + (a' - state.order - correction)
  have hz : 0 ≤ z := by
    have hd := (abs_le.mp hδ).1
    dsimp only [z]
    omega
  have hb : z.toNat ≤ 3 * b := (bitUpdate_shift_bounds b _ hδ).2
  let d : Fin N := ⟨z.toNat, hb.trans_lt hN⟩
  have hcast : (d.val : ℤ) = z := Int.toNat_of_nonneg hz
  have hval : (d.val : ℤ) - (2 * (b : ℤ) - state.order - correction) = a' := by
    rw [hcast]
    dsimp only [z]
    omega
  have heq : state.order + (d.val : ℤ) - 2 * (b : ℤ) + correction = a' := by omega
  have hn : d.val + M ≤ N := (Nat.add_le_add_right hb M).trans hM
  have hf : ∃ i j,
      coeffL (piScale (2 * (b : ℤ) - state.order - correction) (A base) i j) d.val ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hfirst
    refine ⟨i, j, ?_⟩
    change coeffL (piPow _ * A base i j) (d.val : ℤ) ≠ 0
    rwa [coeffL_piPow_mul, hval]
  have hw (e : Fin N) (he : e < d) (i : rows base) (j : cols base) :
      coeffL (piScale (2 * (b : ℤ) - state.order - correction) (A base) i j) e.val = 0 := by
    change coeffL (piPow _ * A base i j) (e.val : ℤ) = 0
    rw [coeffL_piPow_mul]
    apply hzero
    have he' : (e.val : ℤ) < (d.val : ℤ) := by exact_mod_cast he
    omega
  change ∃ next, orderGroupRead base b state.order correction (update state.table) = some next ∧ _
  rw [hresult]
  exact orderGroupRead_spec base b state.order a' correction A d hn heq hf hw

end Counting.FixedJoin
