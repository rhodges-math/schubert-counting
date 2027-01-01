module

public import SchubertCounting.Paper.CountingFixedJoinOrderReadSpec

/-! # Correctness of composing the two group solves in one digit -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {D : Type} [DivisionRing D] [DecidableEq D]
variable {t : Type*} {rows cols : t → Type*} {N M : ℕ}
variable (base : t) [Fintype (rows base)] [Fintype (cols base)]

/-- The needed readback agreement and base order for a group solve. -/
def GroupUpdateCorrect (b : ℕ) (correction a' : ℤ) (state : OrderDigitState D rows cols N)
    (solve : Option ((∀ p, Matrix (rows p × Fin N) (cols p) D) →
      (∀ p, Matrix (rows p × Fin N) (cols p) D)))
    (A : ∀ p, Matrix (rows p) (cols p) (Laur D)) : Prop :=
  match solve with
  | none => state.Represents a' A
  | some update =>
    update state.table =
        (fun p => truncColumns N (piScale (2 * (b : ℤ) - state.order - correction) (A p))) ∧
    |a' - state.order - correction| ≤ (b : ℤ) ∧
    (∃ i j, coeffL (A base i j) a' ≠ 0) ∧
    ∀ i j (d : ℤ), d < a' → coeffL (A base i j) d = 0

/-- One group step is correct when its congruence returns the raw coefficient window. -/
theorem orderGroupStep_correct (b : ℕ) (correction a' : ℤ) (hN : 3 * b < N) (hM : 3 * b + M ≤ N)
    (state : OrderDigitState D rows cols N)
    (solve : Option ((∀ p, Matrix (rows p × Fin N) (cols p) D) →
      (∀ p, Matrix (rows p × Fin N) (cols p) D)))
    (A : ∀ p, Matrix (rows p) (cols p) (Laur D))
    (h : GroupUpdateCorrect base b correction a' state solve A) :
    ∃ next : OrderDigitState D rows cols M,
      orderGroupStep base b correction state solve = some next ∧ next.Represents a' A := by
  cases solve with
  | none =>
      exact ⟨state.restrict, rfl, OrderDigitState.restrict_represents (by omega) h⟩
  | some solve =>
      obtain ⟨hresult, hδ, hfirst, hzero⟩ := h
      exact orderGroupStep_spec base b correction a' hN hM state solve A hresult hδ hfirst hzero

/-- The first update uses the doubled precision. Its result satisfies the second
update's input invariant at the intermediate precision. -/
theorem orderTwoListBit_correct (b : ℕ) (hb : 0 < b) (correctionY correctionX aY aX : ℤ)
    (state : OrderDigitState D rows cols (6 * b))
    (updateY : Option ((∀ p, Matrix (rows p × Fin (2 * (6 * b))) (cols p) D) →
      (∀ p, Matrix (rows p × Fin (2 * (6 * b))) (cols p) D)))
    (updateX : Option ((∀ p, Matrix (rows p × Fin (9 * b)) (cols p) D) →
      (∀ p, Matrix (rows p × Fin (9 * b)) (cols p) D)))
    (AY AX : ∀ p, Matrix (rows p) (cols p) (Laur D))
    (hY : GroupUpdateCorrect base b correctionY aY state.double updateY AY)
    (hX : ∀ mid : OrderDigitState D rows cols (9 * b), mid.Represents aY AY →
      GroupUpdateCorrect base b correctionX aX mid updateX AX) :
    ∃ next : OrderDigitState D rows cols (6 * b),
      orderTwoListBit base b correctionY correctionX state updateY updateX = some next ∧
      next.Represents aX AX := by
  obtain ⟨mid, hm, hmRep⟩ := orderGroupStep_correct (M := 9 * b) base b correctionY aY
    (by omega) (by omega) state.double updateY AY hY
  obtain ⟨next, hn, hnRep⟩ := orderGroupStep_correct (M := 6 * b) base b correctionX aX
    (by omega) (by omega) mid updateX AX (hX mid hmRep)
  refine ⟨next, ?_, hnRep⟩
  unfold orderTwoListBit
  rw [hm]
  exact hn

end Counting.FixedJoin
