module

public import SchubertCounting.Paper.CountingFixedJoinPrecision

/-! # The order and normalized coefficients through a two-list bit step -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {D : Type} [DivisionRing D] {t : Type*} {rows cols : t → Type*}
variable {N M : ℕ}

/-- The normalized coefficient tables for one scalar output and its exact order. -/
structure OrderDigitState (D : Type) (rows cols : t → Type*) (N : ℕ) where
  /-- The exact order of the scalar output. -/
  order : ℤ
  /-- The first `N` Laurent coefficients of each normalized table. -/
  table : ∀ p, Matrix (rows p × Fin N) (cols p) D

/-- A state stores the indicated Laurent tables after a common normalization. -/
def OrderDigitState.Represents (state : OrderDigitState D rows cols N) (a : ℤ)
    (A : ∀ p, Matrix (rows p) (cols p) (Laur D)) : Prop :=
  state.order = a ∧ state.table = fun p => truncColumns N (piScale (-a) (A p))

/-- Interleave zero coefficients when all costs double. -/
def OrderDigitState.double (state : OrderDigitState D rows cols N) :
    OrderDigitState D rows cols (2 * N) where
  order := 2 * state.order
  table p := doubleCoeffWindow (state.table p)

/-- Doubling a state doubles the represented order and the outputs. -/
theorem OrderDigitState.double_represents {state : OrderDigitState D rows cols N} {a : ℤ}
    {A : ∀ p, Matrix (rows p) (cols p) (Laur D)} (h : state.Represents a A) :
    state.double.Represents (2 * a) (fun p => (A p).map orderLaurDouble) := by
  refine ⟨congrArg (2 * ·) h.1, ?_⟩
  funext p
  change doubleCoeffWindow (state.table p) = _
  rw [h.2, doubleCoeffWindow_eq]
  refine congrArg (truncColumns (2 * N)) (Matrix.ext fun i j => ?_)
  change orderLaurDouble (piPow (-a) * A p i j) =
    piPow (-(2 * a)) * orderLaurDouble (A p i j)
  rw [map_mul, orderLaurDouble_piPow, mul_neg]

/-- Retain less precision when an empty list is skipped. -/
def OrderDigitState.restrict (state : OrderDigitState D rows cols N) :
    OrderDigitState D rows cols M where
  order := state.order
  table p := dropCoeffWindow 0 (state.table p)

/-- Restricting a state to a lower precision represents the same order and outputs. -/
theorem OrderDigitState.restrict_represents (hM : M ≤ N)
    {state : OrderDigitState D rows cols N} {a : ℤ}
    {A : ∀ p, Matrix (rows p) (cols p) (Laur D)} (h : state.Represents a A) :
    (state.restrict (M := M)).Represents a A := by
  refine ⟨h.1, ?_⟩
  funext p
  change dropCoeffWindow 0 (state.table p) = _
  rw [h.2, dropCoeffWindow_eq 0 (by simpa using hM)]
  refine congrArg (truncColumns M) (Matrix.ext fun i j => ?_)
  change piPow (-(0 : ℤ)) * _ = _
  simp [piPow_zero]

variable (base : t) [Fintype (rows base)] [Fintype (cols base)] [DecidableEq D]

/-- Normalize the raw readback of a group solve. The correction is one for a
sign step and zero for an ordinary bit. -/
def orderGroupRead (b : ℕ) (a correction : ℤ)
    (raw : ∀ p, Matrix (rows p × Fin N) (cols p) D) : Option (OrderDigitState D rows cols M) := do
  let (d, table) ← normalizeCoeffTables base raw
  return ⟨a + (d : ℤ) - 2 * (b : ℤ) + correction, table⟩

/-- A successful group congruence readback supplies the next order and all normalized tables. -/
theorem orderGroupRead_spec (b : ℕ) (a a' correction : ℤ)
    (A : ∀ p, Matrix (rows p) (cols p) (Laur D)) (d : Fin N) (hM : d.val + M ≤ N)
    (ha' : a + (d.val : ℤ) - 2 * (b : ℤ) + correction = a')
    (hfirst : ∃ i j, coeffL (piScale (2 * (b : ℤ) - a - correction) (A base) i j) d.val ≠ 0)
    (hzero : ∀ (e : Fin N), e < d → ∀ i j,
      coeffL (piScale (2 * (b : ℤ) - a - correction) (A base) i j) e.val = 0) :
    ∃ state : OrderDigitState D rows cols M,
      orderGroupRead base b a correction
        (fun p => truncColumns N (piScale (2 * (b : ℤ) - a - correction) (A p))) = some state ∧
      state.Represents a' A := by
  unfold orderGroupRead
  rw [normalizeCoeffTables_eq base _ d hM hfirst hzero]
  refine ⟨_, rfl, ha', ?_⟩
  funext p
  refine congrArg (truncColumns M) (Matrix.ext fun i j => ?_)
  change piPow (-(d.val : ℤ)) * (piPow (2 * (b : ℤ) - a - correction) * A p i j) =
    piPow (-a') * A p i j
  rw [← mul_assoc, piPow_mul]
  congr 2
  omega

/-- An empty list skips its solve and retains the next requested precision. -/
def orderGroupStep (b : ℕ) (correction : ℤ) (state : OrderDigitState D rows cols N)
    (solve : Option ((∀ p, Matrix (rows p × Fin N) (cols p) D) →
      (∀ p, Matrix (rows p × Fin N) (cols p) D))) :
    Option (OrderDigitState D rows cols M) :=
  match solve with
  | none => some state.restrict
  | some update => orderGroupRead base b state.order correction (update state.table)

/-- Update the second list at doubled precision, then the first list at
the intermediate precision. -/
def orderTwoListBit (b : ℕ) (correctionY correctionX : ℤ)
    (state : OrderDigitState D rows cols (6 * b))
    (updateY : Option ((∀ p, Matrix (rows p × Fin (2 * (6 * b))) (cols p) D) →
      (∀ p, Matrix (rows p × Fin (2 * (6 * b))) (cols p) D)))
    (updateX : Option ((∀ p, Matrix (rows p × Fin (9 * b)) (cols p) D) →
      (∀ p, Matrix (rows p × Fin (9 * b)) (cols p) D))) :
    Option (OrderDigitState D rows cols (6 * b)) := do
  let y : OrderDigitState D rows cols (9 * b) ← orderGroupStep base b correctionY
      state.double updateY
  orderGroupStep base b correctionX y updateX

end Counting.FixedJoin
