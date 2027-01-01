module

public import SchubertCounting.Paper.CountingFixedJoinProductScalarGroups
public import SchubertCounting.Paper.CountingFixedJoinProductSignedCoeffs

/-! # Correctness of one signed product digit -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] {ι κ : Type} {hX hY : ℕ}

/-- Doubling exponents doubles an attained common order. -/
theorem ProductHasOrder.double {O : ProductLaurentTables ι κ E hX hY} {a : ℤ}
    (hO : ProductHasOrder O a) : ProductHasOrder (fun p => (O p).map orderLaurDouble) (2 * a) := by
  refine ⟨?_, ?_⟩
  · intro p i j d hd
    change coeffL (piPow (-(2 * a)) * orderLaurDouble (O p i j)) d = 0
    rw [← mul_neg, ← orderLaurDouble_piPow, ← map_mul, orderLaurDouble_coeff]
    by_cases hn : d % 2 = 0
    · rw [ite_eq_left hn]
      exact hO.1 p i j (d / 2) (by omega)
    · rw [ite_eq_right hn]
  · obtain ⟨i, j, h⟩ := hO.2
    exact ⟨i, j, by simpa only [Matrix.map_apply, orderLaurDouble_coeff_even] using h⟩

namespace ProductScalarModel

variable {D S : Type} [DivisionRing D] [Field S] [Algebra E D]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s h : ℕ}

variable (M : ProductScalarModel E D S ι κ s hX hY h)

local notation "Coeffs" => Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E)
local notation "base" => ((JoinPoint.base, JoinPoint.base) : JoinPoint ι × JoinPoint κ)
local notation "budget" => (2 * hX * s)

private theorem scaled_unit (R : Coeffs) (d : ℤ)
    (hR : ∀ p, IsUnit (productLaurPencil R M.TX M.TY M.eX M.eY p)) :
    IsUnit (M.square (fun l => piScale d (R l))) := by
  apply (M.base_unit _ (Nat.le_succ s)).mp
  rw [productLaurPencil_scale]
  let P := productLaurPencil R M.TX M.TY M.eX M.eY base
  have hP : piScale d P = Matrix.scalar _ (piPow d) * P := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.scalar_apply, Matrix.diagonal_mul]
    rfl
  change IsUnit (piScale d P)
  rw [hP]
  exact ((isUnit_iff_ne_zero.mpr (piPow_ne_zero' d)).map (Matrix.scalar _)).mul (hR base)

private theorem scaled_output (R : Coeffs) (u v : Fin s → Laur E) (c : ℤ)
    (hR : ∀ p, IsUnit (productLaurPencil R M.TX M.TY M.eX M.eY p)) :
    M.output (fun l => piScale (-c) (R l)) u v = fun p => piScale c (M.output R u v p) := by
  funext p
  simpa only [neg_neg] using
    productLaurOutput_pencilScale (-c) R M.TX M.TY M.eX M.eY u v p ((hR p).map Matrix.detMonoidHom)

private theorem scaled_zero (R : Coeffs) (u v : Fin s → Laur E) (c : ℤ)
    (hR : ∀ p, IsUnit (productLaurPencil R M.TX M.TY M.eX M.eY p)) :
    M.output (fun l => piScale (-c) (R l)) u v base = 0 ↔ M.output R u v base = 0 := by
  rw [M.scaled_output R u v c hR]
  constructor
  · intro hz
    refine Matrix.ext fun i j => ?_
    have hZ : piPow c * M.output R u v base i j = 0 := congrFun (congrFun hz i) j
    exact (mul_eq_zero.mp hZ).resolve_left (piPow_ne_zero' c)
  · intro hz
    change piScale c (M.output R u v base) = 0
    rw [hz]
    exact Matrix.ext fun i j => mul_zero _

private theorem doubled_unit (C : Coeffs) (hC : IsUnit (M.square C)) :
    IsUnit (M.square (fun l => (C l).map orderLaurDouble)) := by
  apply (M.base_unit _ (Nat.le_succ s)).mp
  rw [productLaurPencil_double]
  exact (SkewFields.isUnit_map_iff orderLaurDouble _).mpr (M.pointUnit C hC base)

private theorem doubled_output (C : Coeffs) (u v : Fin s → E) (hC : IsUnit (M.square C)) :
    M.output (fun l => (C l).map orderLaurDouble) (MNSeries.C ∘ u) (MNSeries.C ∘ v) =
      fun p => (M.output C (MNSeries.C ∘ u) (MNSeries.C ∘ v) p).map orderLaurDouble := by
  have hu : orderLaurDouble ∘ (MNSeries.C ∘ u : Fin s → Laur E) = MNSeries.C ∘ u :=
    funext fun i => sampleDouble_C (u i)
  have hv : orderLaurDouble ∘ (MNSeries.C ∘ v : Fin s → Laur E) = MNSeries.C ∘ v :=
    funext fun i => sampleDouble_C (v i)
  funext p
  have h := productLaurOutput_double C M.TX M.TY M.eX M.eY (MNSeries.C ∘ u) (MNSeries.C ∘ v) p
    ((M.pointUnit C hC p).map Matrix.detMonoidHom)
  rwa [hu, hv] at h

private theorem doubled_zero (C : Coeffs) (u v : Fin s → E) (hC : IsUnit (M.square C)) :
    M.output (fun l => (C l).map orderLaurDouble) (MNSeries.C ∘ u) (MNSeries.C ∘ v) base = 0 ↔
      M.output C (MNSeries.C ∘ u) (MNSeries.C ∘ v) base = 0 := by
  rw [M.doubled_output C u v hC]
  constructor
  · intro hz
    refine Matrix.ext fun i j => laur_ext fun a => ?_
    have he : orderLaurDouble (M.output C (MNSeries.C ∘ u) (MNSeries.C ∘ v) base i j) = 0 :=
      congrFun (congrFun hz i) j
    rw [← orderLaurDouble_coeff_even, he, Matrix.zero_apply, coeffL_zero, coeffL_zero]
  · intro hz
    change (M.output C (MNSeries.C ∘ u) (MNSeries.C ∘ v) base).map orderLaurDouble = 0
    rw [hz, Matrix.map_zero _ (map_zero _)]

variable [DecidableEq E]

/-- The two group contracts and the exact Laurent data they consume during one digit. -/
theorem digit_phases (C : Coeffs) (u v : Fin s → E) (sgn : Bool) (bitsX : ι → Bool)
    (bitsY : κ → Bool)
    (hC : IsUnit (M.square C)) :
    let c := productSignCorrection sgn
    let u₀ : Fin s → Laur E := MNSeries.C ∘ u
    let v₀ : Fin s → Laur E := MNSeries.C ∘ v
    let C₀ := fun l => (C l).map orderLaurDouble
    let CY := productCorrectY sgn bitsY C₀
    let CX := productCorrectX sgn bitsX CY
    let by₀ : Option κ → Bool := fun j => j.elim sgn bitsY
    let bx₀ : Option ι → Bool := fun i => i.elim sgn bitsX
    IsUnit (M.square CX) ∧ (M.output CX u₀ v₀ base = 0 ↔ M.output C u₀ v₀ base = 0) ∧
    ∀ a (state : ProductOrderState ι κ E hX hY (6 * budget)), ProductHasOrder (M.output C u₀ v₀) a →
      state.Represents a (M.output C u₀ v₀) →
      ∃ dY dX, IsUnit (M.square C₀) ∧ IsUnit (M.square CY) ∧
        ProductHasOrder (M.output C₀ u₀ v₀) (2 * a) ∧
        state.double.Represents (2 * a) (M.output C₀ u₀ v₀) ∧
        ProductHasOrder (M.output CY u₀ v₀) (dY + c) ∧
            ProductHasOrder (M.output CX u₀ v₀) (dX + c) ∧
        GroupUpdateCorrect base budget c (dY + c) state.double
          (if Fintype.card κ = 0 then none else some (updateYTables M.TY M.eY budget by₀))
              (M.output CY u₀ v₀) ∧
        (∀ mid : ProductOrderState ι κ E hX hY (9 * budget),
            mid.Represents (dY + c) (M.output CY u₀ v₀) →
          GroupUpdateCorrect base budget c (dX + c) mid
            (if Fintype.card ι = 0 then none else some (updateXTables M.TX M.eX budget bx₀))
            (M.output CX u₀ v₀)) ∧
        |dX + c - 2 * a| ≤ 2 * ((budget : ℤ) + 1) := by
  dsimp only
  let c := productSignCorrection sgn
  let u₀ : Fin s → Laur E := MNSeries.C ∘ u
  let v₀ : Fin s → Laur E := MNSeries.C ∘ v
  let by₀ : Option κ → Bool := fun j => j.elim sgn bitsY
  let bx₀ : Option ι → Bool := fun i => i.elim sgn bitsX
  let C₀ := fun l => (C l).map orderLaurDouble
  let Yraw := productYBitCoeffs by₀ C₀
  let CY := productCorrectY sgn bitsY C₀
  let Xraw := productXBitCoeffs bx₀ CY
  let CX := productCorrectX sgn bitsX CY
  have hC₀ : IsUnit (M.square C₀) := M.doubled_unit C hC
  obtain ⟨hYraw, hYzero, hYdelta⟩ := M.compareY C₀ u₀ v₀ by₀ hC₀
  have hCY : IsUnit (M.square CY) := M.scaled_unit Yraw (-c) hYraw
  obtain ⟨hXraw, hXzero, hXdelta⟩ := M.compareX CY u₀ v₀ bx₀ hCY
  have hCX : IsUnit (M.square CX) := M.scaled_unit Xraw (-c) hXraw
  have hY0 : M.output CY u₀ v₀ base = 0 ↔ M.output C₀ u₀ v₀ base = 0 :=
    (M.scaled_zero Yraw u₀ v₀ c hYraw).trans hYzero
  have hX0 : M.output CX u₀ v₀ base = 0 ↔ M.output CY u₀ v₀ base = 0 :=
    (M.scaled_zero Xraw u₀ v₀ c hXraw).trans hXzero
  refine ⟨hCX, hX0.trans (hY0.trans (M.doubled_zero C u v hC)), ?_⟩
  intro a state hO hRep
  have hDouble : M.output C₀ u₀ v₀ = fun p => (M.output C u₀ v₀ p).map orderLaurDouble :=
    M.doubled_output C u v hC
  have hO₀ : ProductHasOrder (M.output C₀ u₀ v₀) (2 * a) := hDouble.symm ▸ hO.double
  have hRep₀ : state.double.Represents (2 * a) (M.output C₀ u₀ v₀) :=
    hDouble.symm ▸ OrderDigitState.double_represents (state := state) hRep
  obtain ⟨dY, hRawY⟩ := M.exists_hasOrder Yraw u₀ v₀
    ((M.base_unit Yraw (Nat.le_succ s)).mp (hYraw base))
    (fun hz => (ProductHasOrder.base_ne_zero hO₀) (hYzero.mp hz))
  have hOY : ProductHasOrder (M.output CY u₀ v₀) (dY + c) :=
    (M.scaled_output Yraw u₀ v₀ c hYraw).symm ▸ hRawY.piScale_of_order c
  obtain ⟨dX, hRawX⟩ := M.exists_hasOrder Xraw u₀ v₀
    ((M.base_unit Xraw (Nat.le_succ s)).mp (hXraw base))
    (fun hz => (ProductHasOrder.base_ne_zero hOY) (hXzero.mp hz))
  have hOX : ProductHasOrder (M.output CX u₀ v₀) (dX + c) :=
    (M.scaled_output Xraw u₀ v₀ c hXraw).symm ▸ hRawX.piScale_of_order c
  let yUpdate : Option (ProductJoinTables ι κ E hX hY (2 * (6 * budget)) →
      ProductJoinTables ι κ E hX hY (2 * (6 * budget))) := if Fintype.card κ = 0 then none
          else some (updateYTables M.TY M.eY budget by₀)
  let xUpdate : Option (ProductJoinTables ι κ E hX hY (9 * budget) →
      ProductJoinTables ι κ E hX hY (9 * budget)) := if Fintype.card ι = 0 then none
          else some (updateXTables M.TX M.eX budget bx₀)
  have hReadY : GroupUpdateCorrect base budget c (dY + c) state.double yUpdate
      (M.output CY u₀ v₀) := by
    by_cases hEmpty : Fintype.card κ = 0
    · have he : CY = C₀ := productCorrectY_empty sgn bitsY C₀ hEmpty
      have hOrder : dY + c = 2 * a := hOY.unique (he.symm ▸ hO₀)
      simp only [yUpdate, ite_eq_left hEmpty, GroupUpdateCorrect, hOrder, he]
      exact hRep₀
    · simp only [yUpdate, ite_eq_right hEmpty]
      exact M.readY C₀ u₀ v₀ by₀ (2 * a) dY c hC₀ hO₀ hRawY state.double hRep₀
  have hReadX (mid : ProductOrderState ι κ E hX hY (9 * budget))
      (hm : mid.Represents (dY + c) (M.output CY u₀ v₀)) :
      GroupUpdateCorrect base budget c (dX + c) mid xUpdate (M.output CX u₀ v₀) := by
    by_cases hEmpty : Fintype.card ι = 0
    · have he : CX = CY := productCorrectX_empty sgn bitsX CY hEmpty
      have hOrder : dX + c = dY + c := hOX.unique (he.symm ▸ hOY)
      simp only [xUpdate, ite_eq_left hEmpty, GroupUpdateCorrect, hOrder, he]
      exact hm
    · simp only [xUpdate, ite_eq_right hEmpty]
      exact M.readX CY u₀ v₀ bx₀ (dY + c) dX c hCY hOY hRawX mid hm
  have hYsz : s * hX ≤ budget := by rw [Nat.mul_comm s]; simp only [Nat.mul_assoc]; omega
  have hdY := (hYdelta (2 * a) dY hO₀ hRawY).trans
      (by exact_mod_cast hYsz : ((s * hX : ℕ) : ℤ) ≤ budget)
  have hdX := (hXdelta (dY + c) dX hOY hRawX).trans
      (by exact_mod_cast M.states_le_budget : (s : ℤ) ≤ budget)
  have hc : |c| ≤ 1 := by cases sgn <;> decide
  have hd : |dX + c - 2 * a| ≤ 2 * ((budget : ℤ) + 1) := by
    calc
      |dX + c - 2 * a| = |(dX - (dY + c)) + (dY - 2 * a) + (c + c)| := by congr 1; omega
      _ ≤ |dX - (dY + c)| + |dY - 2 * a| + |c + c| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ 2 * ((budget : ℤ) + 1) := by
        have hcc := abs_add_le c c
        omega
  exact ⟨dY, dX, hC₀, hCY, hO₀, hRep₀, hOY, hOX, hReadY, hReadX, hd⟩

/-- A digit preserves fullness and zero status. For a nonzero scalar, the two
finite solves return a state representing the exact next integral windows. -/
theorem digit_correct_bound (C : Coeffs) (u v : Fin s → E) (sgn : Bool) (bitsX : ι → Bool)
    (bitsY : κ → Bool)
    (hC : IsUnit (M.square C)) :
    let R := productSignedDigit sgn bitsX bitsY C
    let u₀ : Fin s → Laur E := MNSeries.C ∘ u
    let v₀ : Fin s → Laur E := MNSeries.C ∘ v
    IsUnit (M.square R) ∧ (M.output R u₀ v₀ base = 0 ↔ M.output C u₀ v₀ base = 0) ∧
    ∀ a (state : ProductOrderState ι κ E hX hY (6 * budget)), ProductHasOrder (M.output C u₀ v₀) a →
      state.Represents a (M.output C u₀ v₀) →
      ∃ d next, productOrderBit M.TX M.TY M.eX M.eY budget sgn bitsX bitsY state = some next ∧
        ProductHasOrder (M.output R u₀ v₀) d ∧ next.Represents d (M.output R u₀ v₀) ∧
        |d - 2 * a| ≤ 2 * ((budget : ℤ) + 1) := by
  have h := M.digit_phases C u v sgn bitsX bitsY hC
  refine ⟨h.1, h.2.1, ?_⟩
  intro a state hO hRep
  obtain ⟨dY, dX, -, -, -, -, -, hOX, hY, hX, hd⟩ := h.2.2 a state hO hRep
  let c := productSignCorrection sgn
  obtain ⟨next, hn, hNext⟩ := orderTwoListBit_correct base budget M.budget_pos c c
    (dY + c) (dX + c) state _ _ _ _ hY hX
  exact ⟨dX + c, next, hn, hOX, hNext, hd⟩

/-- The exact next signed state, at the original table precision. -/
theorem digit_correct (C : Coeffs) (u v : Fin s → E) (sgn : Bool) (bitsX : ι → Bool)
    (bitsY : κ → Bool)
    (hC : IsUnit (M.square C)) :
    let R := productSignedDigit sgn bitsX bitsY C
    let u₀ : Fin s → Laur E := MNSeries.C ∘ u
    let v₀ : Fin s → Laur E := MNSeries.C ∘ v
    IsUnit (M.square R) ∧ (M.output R u₀ v₀ base = 0 ↔ M.output C u₀ v₀ base = 0) ∧
    ∀ a (state : ProductOrderState ι κ E hX hY (6 * budget)), ProductHasOrder (M.output C u₀ v₀) a →
      state.Represents a (M.output C u₀ v₀) →
      ∃ d next, productOrderBit M.TX M.TY M.eX M.eY budget sgn bitsX bitsY state = some next ∧
        ProductHasOrder (M.output R u₀ v₀) d ∧ next.Represents d (M.output R u₀ v₀) := by
  obtain ⟨hU, hZ, hStep⟩ := M.digit_correct_bound C u v sgn bitsX bitsY hC
  refine ⟨hU, hZ, ?_⟩
  intro a state hO hRep
  obtain ⟨d, next, hnext, hD, hNextRep, -⟩ := hStep a state hO hRep
  exact ⟨d, next, hnext, hD, hNextRep⟩

end ProductScalarModel

end Counting.FixedJoin
