
module

public import SchubertCounting.Paper.CountingFixedJoinDigitLoopCode
public import SchubertCounting.Paper.CountingFixedJoinProductNormalizeSpec
public import SchubertCounting.Paper.CountingFixedJoinDigitCorrect
public import SchubertCounting.Paper.CountingFixedJoinProductLaurent

/-! # Correspondence between the signed state code and its typed order -/

@[expose] public section

namespace Counting.FixedJoin

open FPLinearAlgebra LinearProgramming Matrix SkewFields

variable (F : FieldCode)
variable {z : List Bool} {l r hX hY N M : ℕ}

/-- Encode the exact order modulo the word width and the complete normalized table. -/
def productOrderStateCode (U : ℕ)
    (s : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY N) : List Bool :=
  [true] ++ word U s.order ++ productTablesCode F s.table

/-- A state code starts with the success bit. -/
@[simp] theorem productOrderStateCode_success (U : ℕ)
    (s : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY N) :
    ((productOrderStateCode F U s)[0]?.getD false) = true := rfl

/-- The order word is read back from a state code. -/
theorem productOrderStateCode_word (U : ℕ)
    (s : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY N) :
    ((productOrderStateCode F U s).drop 1).take U = word U s.order := by
  change (word U s.order ++ productTablesCode F s.table).take U = _
  exact List.take_left' (length_word _ _)

/-- The tables are read back from a state code. -/
theorem productOrderStateCode_table (U : ℕ)
    (s : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY N) :
    (productOrderStateCode F U s).drop (1 + U) = productTablesCode F s.table := by
  rw [← List.drop_drop]
  change (word U s.order ++ productTablesCode F s.table).drop U = _
  exact List.drop_left' (length_word _ _)

/-- A state code has the fixed state width. -/
theorem productOrderStateCode_length (eX : Fin hX) (eY : Fin hY) (b U : ℕ)
    (s : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY (6 * b)) :
    (productOrderStateCode F U s).length =
      productOrderStateWidth F z (productShapeOf (l := l) (r := r) eX eY) b U := by
  unfold productOrderStateCode productOrderStateWidth
  have hT : (productTablesCode F s.table).length = ((l + 2) * (r + 2)) *
      coeffTableWidth F z ((hX + hX) * (hY + hY)) ((hX + hX) * (hY + hY)) (6 * b) := by
    unfold productTablesCode coeffTablesCode
    apply length_flatMap_range_const
    intro i
    split_ifs
    · exact coeffWindowCode_length F _
    · exact List.length_replicate
  simp only [List.length_append, List.length_singleton, length_word, hT, productShapeOf,
    ProductJoinCodeShape.points, ProductJoinCodeShape.capacity]

/-- A correct group update gives the next state, and normalizing the coded tables computes its code.
-/
theorem normalizeProductGroupS_correct
    (eX : Fin hX) (eY : Fin hY) (b correction U : ℕ) (a' : ℤ)
    (hN : 3 * b < N) (hM : 3 * b + M ≤ N)
    (state : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY N)
    (update : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N →
      ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (A : ∀ p : JoinPoint (Fin l) × JoinPoint (Fin r),
      Matrix (ProductJoinIndex hX hY p) (ProductJoinIndex hX hY p) (Laur (F.K z)))
    (hc : GroupUpdateCorrect (.base, .base) b correction a' state (some update) A) :
    let d := productShapeOf (l := l) (r := r) eX eY
    ∃ next : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY M,
      orderGroupStep (.base, .base) b correction state (some update) = some next ∧
      next.Represents a' A ∧
      normalizeCoeffTablesS F z (productTablesCode F (update state.table)) (word U state.order)
        d.capacity d.capacity N M d.points 0 b correction = productOrderStateCode F U next := by
  intro d
  obtain ⟨hUpdate, hDelta, hFirst, hZero⟩ := hc
  let z₀ := 2 * (b : ℤ) + (a' - state.order - correction)
  have hz : 0 ≤ z₀ := by
    have h := (abs_le.mp hDelta).1
    dsimp [z₀]
    omega
  have hb : z₀.toNat ≤ 3 * b := (bitUpdate_shift_bounds b _ hDelta).2
  let t : Fin N := ⟨z₀.toNat, hb.trans_lt hN⟩
  have ht : (t.val : ℤ) = z₀ := Int.toNat_of_nonneg hz
  have hVal : (t.val : ℤ) - (2 * (b : ℤ) - state.order - correction) = a' := by
    rw [ht]
    dsimp [z₀]
    omega

  have hRawFirst : ∃ i j, update state.table (.base, .base) (i, t) j ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hFirst
    refine ⟨i, j, ?_⟩
    rw [hUpdate]
    change coeffL (piPow (2 * (b : ℤ) - state.order - correction) * A (.base, .base) i j) t.val ≠ 0
    rwa [coeffL_piPow_mul, hVal]
  have hRawZero : ∀ (s : Fin N), s < t → ∀ i j, update state.table (.base, .base) (i, s) j = 0 := by
    intro s hs i j
    rw [hUpdate]
    change coeffL (piPow (2 * (b : ℤ) - state.order - correction) * A (.base, .base) i j) s.val = 0
    rw [coeffL_piPow_mul]
    apply hZero
    have hst : (s.val : ℤ) < (t.val : ℤ) := by exact_mod_cast hs
    omega
  let next : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY M :=
    ⟨state.order + (t.val : ℤ) - 2 * (b : ℤ) + correction,
      fun p => dropCoeffWindow t.val (update state.table p)⟩
  have hStep : orderGroupStep (.base, .base) b correction state (some update) = some next := by
    simp only [orderGroupStep, orderGroupRead, normalizeCoeffTables]
    rw [coeffWindowOrder_eq _ t hRawFirst hRawZero]
    rfl
  obtain ⟨s, hs, hsRep⟩ := orderGroupStep_correct (.base, .base) b correction a' hN hM
    state (some update) A ⟨hUpdate, hDelta, hFirst, hZero⟩
  have hEq := Option.some.inj (hs.symm.trans hStep)
  refine ⟨next, hStep, hEq ▸ hsRep, ?_⟩
  exact normalizeProductTablesCode_eq F (update state.table) eX eY t hRawFirst hRawZero
    U b correction state.order

/-- Exact correspondence for a group, including the precision reduction for an empty list. -/
theorem productGroupCode_correct
    (eX : Fin hX) (eY : Fin hY) (b correction U : ℕ) (a' : ℤ) (skip : Prop) [Decidable skip]
    (hN : 3 * b < N) (hM : 3 * b + M ≤ N)
    (state : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY N)
    (update : ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N →
      ProductJoinTables (Fin l) (Fin r) (F.K z) hX hY N)
    (A : ∀ p : JoinPoint (Fin l) × JoinPoint (Fin r),
      Matrix (ProductJoinIndex hX hY p) (ProductJoinIndex hX hY p) (Laur (F.K z)))
    (R : List Bool) (hR : ¬ skip → R = productTablesCode F (update state.table))
    (hc : GroupUpdateCorrect (.base, .base) b correction a' state
      (if skip then none else some update) A) :
    let d := productShapeOf (l := l) (r := r) eX eY
    ∃ next : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY M,
      orderGroupStep (.base, .base) b correction state
          (if skip then none else some update) = some next ∧
      next.Represents a' A ∧
      (if skip then keepProductGroupS F z (word U state.order)
          (productTablesCode F state.table) d N M
       else normalizeCoeffTablesS F z R (word U state.order) d.capacity d.capacity N M d.points
           0 b correction)
        = productOrderStateCode F U next := by
  intro d
  by_cases hs : skip
  · have hc' : state.Represents a' A := by simpa only [ite_eq_left hs, GroupUpdateCorrect] using hc
    rw [ite_eq_left hs, ite_eq_left hs]
    refine ⟨state.restrict, rfl, OrderDigitState.restrict_represents (by omega) hc', ?_⟩
    unfold keepProductGroupS productOrderStateCode OrderDigitState.restrict
    exact congrArg (fun tail => [true] ++ word U state.order ++ tail)
      (dropProductTablesCode_eq (M := M) F state.table eX eY 0)
  · rw [ite_eq_right hs, ite_eq_right hs]
    have hc' : GroupUpdateCorrect (.base, .base) b correction a' state (some update) A := by
      simpa only [ite_eq_right hs] using hc
    rw [hR hs]
    exact normalizeProductGroupS_correct F eX eY b correction U a' hN hM state update A hc'

/-- Compose the two verified group steps, including the initial doubling and header reads. -/
theorem productSignedOrderStepS_of_groups
    (X Y costX costY : List Bool) (eX : Fin hX) (eY : Fin hY) (b U W t : ℕ)
    (state next : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY (6 * b))
    (mid : ProductOrderState (Fin l) (Fin r) (F.K z) hX hY (9 * b))
    (hY : let d := productShapeOf (l := l) (r := r) eX eY
      secondProductGroupS F z Y (joinDigitFlagsS costY W (t - 1) r (decide (t = 0)))
        (word U state.double.order) (productTablesCode F state.double.table) d b
            (if t = 0 then 1 else 0) =
        productOrderStateCode F U mid)
    (hX : let d := productShapeOf (l := l) (r := r) eX eY
      firstProductGroupS F z X (joinDigitFlagsS costX W (t - 1) l (decide (t = 0)))
        (word U mid.order) (productTablesCode F mid.table) d b (if t = 0 then 1 else 0) =
        productOrderStateCode F U next) :
    productSignedOrderStepS F z X Y costX costY (productOrderStateCode F U state)
      (productShapeOf (l := l) (r := r) eX eY) b U W t = productOrderStateCode F U next := by

  unfold productSignedOrderStepS
  simp only [productOrderStateCode_success, ite_true, productOrderStateCode_word,
      productOrderStateCode_table]
  rw [doubleProductTablesCode_eq F state.table eX eY, wadd_word, ← two_mul]
  let middle := secondProductGroupS F z Y (joinDigitFlagsS costY W (t - 1) r (decide (t = 0)))
    (word U state.double.order) (productTablesCode F state.double.table)
    (productShapeOf (l := l) (r := r) eX eY) b (if t = 0 then 1 else 0)
  change (if middle[0]?.getD false then
    firstProductGroupS F z X (joinDigitFlagsS costX W (t - 1) l (decide (t = 0)))
      ((middle.drop 1).take U) (middle.drop (1 + U))
      (productShapeOf (l := l) (r := r) eX eY) b (if t = 0 then 1 else 0) else [false]) = _
  have hm : middle = productOrderStateCode F U mid := hY
  rw [hm]
  simpa only [productOrderStateCode_success, ite_true, productOrderStateCode_word,
      productOrderStateCode_table]
    using hX

end Counting.FixedJoin
