module

public import SchubertCounting.Paper.CountingSpanChartConj
public import SchubertCounting.Paper.CountingValuedChartPath

/-! # Evaluating a chart word in matrix units and in the lifted action -/

@[expose] public section

namespace Counting

open Matrix
open scoped TensorProduct

variable {m : ℕ} {K M : Type*}

/-- Evaluate a chart word, consuming a coefficient at each omission or descent. -/
def deodharWordProduct [Monoid M] (f : Fin m → DeodharStep → K → M) :
    List (Fin m) → List DeodharStep → (ℕ → K) → M
  | [], _, _ => 1
  | _ :: _, [], _ => 1
  | i :: word, .up :: steps, q => f i .up (q 0) * deodharWordProduct f word steps q
  | i :: word, .stay :: steps, q =>
    f i .stay (q 0) * deodharWordProduct f word steps (fun j => q (j + 1))
  | i :: word, .down :: steps, q =>
    f i .down (q 0) * deodharWordProduct f word steps (fun j => q (j + 1))

/-- Word evaluation splits over a concatenation, shifting by the consumed coefficients. -/
theorem deodharWordProduct_append [Monoid M] (f : Fin m → DeodharStep → K → M)
    {w : List (Fin m)} {s : List DeodharStep} (h : s.length = w.length)
    (w' : List (Fin m)) (s' : List DeodharStep) (q : ℕ → K) :
    deodharWordProduct f (w ++ w') (s ++ s') q =
      deodharWordProduct f w s q *
        deodharWordProduct f w' s' (fun j => q (j + deodharCount s)) := by
  induction w generalizing s q with
  | nil =>
    have hs : s = [] := List.length_eq_zero_iff.mp h
    subst s
    simp [deodharWordProduct, deodharCount]
  | cons i w ih =>
    cases s with
    | nil => simp at h
    | cons a s =>
      have h' : s.length = w.length := by simpa using h
      cases a <;> simp [deodharWordProduct, ih h', deodharCount, mul_assoc,
        Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

variable [DivisionRing K]

/-- The matrix unit for one chart step. -/
def deodharLetterUnit (i : Fin m) (step : DeodharStep) (q : K) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
  match step with
  | .up => permMatrixUnit K (m + 1) (adjSwap i)
  | .stay => simpleLowerUnit (n := m + 1) i q
  | .down => simpleUpperUnit (n := m + 1) i q *
      permMatrixUnit K (m + 1) (adjSwap i)

/-- The matrix product of a chart word as a unit. -/
def deodharProdUnit (word : List (Fin m)) (steps : List DeodharStep) (q : ℕ → K) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
  deodharWordProduct deodharLetterUnit word steps q

/-- The unit product has the same entries as the existing chart matrix product. -/
theorem deodharProdUnit_val (word : List (Fin m)) (steps : List DeodharStep) (q : ℕ → K) :
    (deodharProdUnit word steps q).val = deodharProd (n := m + 1) word steps q := by
  unfold deodharProdUnit
  induction word generalizing steps q with
  | nil => rfl
  | cons i word ih =>
    cases steps with
    | nil => rfl
    | cons step steps =>
      cases step <;> simp only [deodharWordProduct, deodharProd, Units.val_mul, ih] <;> rfl

/-- Recover the lower matrix unit by cancelling the terminal selected permutation. -/
def deodharLowerUnit (σ : Equiv.Perm (Fin (m + 1))) (word : List (Fin m))
    (steps : List DeodharStep) (q : ℕ → K) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ :=
  permMatrixUnit K (m + 1) σ * deodharProdUnit word steps q *
    (permMatrixUnit K (m + 1) (σ * deodharPerm (n := m + 1) word steps))⁻¹

/-- The selected exchanges cancel leaving exactly the conjugated shear product. -/
theorem deodharLowerUnit_val (σ : Equiv.Perm (Fin (m + 1))) (word : List (Fin m))
    (steps : List DeodharStep) (q : ℕ → K) :
    (deodharLowerUnit σ word steps q).val = deodharLower σ word steps q := by
  unfold deodharLowerUnit
  rw [Units.val_mul, Units.val_mul, deodharProdUnit_val]
  change permBlock σ * deodharProd (n := m + 1) word steps q *
    permBlock (σ * deodharPerm (n := m + 1) word steps)⁻¹ = _
  rw [permBlock_mul_deodharProd, Matrix.mul_assoc, permBlock_mul, mul_inv_cancel, permBlock_one,
    Matrix.mul_one]

variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V] [Module ℚ V]

/-- The action of one chart letter, before commuting selected exchanges. -/
noncomputable def rowDeodharLetter (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (i : Fin m) (step : DeodharStep) (q : K) :
    Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
  match step with
  | .up => rowPermutationLift ν ψ m (adjSwap i)
  | .stay => rowLowerLift ν ψ (simpleLowerUnit (n := m + 1) i q)
  | .down => rowUpperLift ν ψ (simpleUpperUnit (n := m + 1) i q) *
      rowPermutationLift ν ψ m (adjSwap i)

/-- The product of the original lifts along the chart word. -/
noncomputable def rowDeodharLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (word : List (Fin m)) (steps : List DeodharStep) (q : ℕ → K) :
    Equiv.Perm ((Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ × (V ⊗[ℚ] V)) :=
  deodharWordProduct (rowDeodharLetter ν ψ) word steps q

/-- The trivial matrix gives the identity lower lift. -/
theorem rowLowerLift_one (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) :
    rowLowerLift (m := m) ν ψ 1 = 1 := by
  simp [rowLowerLift, rowTriangularLift, rowOrderFactor, rowUpperLift_one]

end Counting
