module

public import SchubertCounting.Paper.CountingOrderPriceTensor
public import SchubertCounting.Paper.CountingIncidenceCompletionOrder
public import SchubertCounting.Paper.CountingCostedPencil

/-! # Laurent coefficients for the price queries

Each typed letter carries its own power of the central Laurent parameter.
The completed and individual row queries use the same incidence update coefficients.
-/

@[expose] public section

namespace Counting.OrderPrice

open Matrix SkewFields Incidence

variable {k m v ι R : Type*} [Field k] [Fintype ι] [Ring R]

/-- Weight each nonconstant coefficient by the cost of its letter. -/
noncomputable def valuedCoefficients (C : Option ι → Matrix m v k) (w : ι → ℤ) :
    Option ι → Matrix m v (Laur k) :=
  fun l => (C l).map fun c => MNSeries.C c * piPow (l.elim 0 w)

/-- Weighting the coefficients is the same as weighting each substituted letter. -/
theorem evalOverRing_valued (C : Option ι → Matrix m v k) (w : ι → ℤ)
    (φ : Laur k →+* R) (X : ι → R) :
    evalOverRing φ (valuedCoefficients C w) X =
      evalOverRing (φ.comp MNSeries.C) C (fun l => φ (piPow (w l)) * X l) := by
  ext i j
  simp only [evalOverRing, valuedCoefficients, Matrix.map_apply, Option.elim_none,
    Option.elim_some, piPow_zero, mul_one, RingHom.comp_apply, map_mul, mul_assoc]

/-- The generic evaluation is the existing signed-cost pencil over the two-group field. -/
theorem twoGroupPencilLaur_valued {I J : Type*} [Fintype I] [Fintype J] [LinearOrder I]
    [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J] (C : Option (I ⊕ J) → Matrix m v k)
    (w : I ⊕ J → ℤ) :
    twoGroupPencilLaur (valuedCoefficients C w) = twoGroupCostedPencil C w := by
  change evalOverRing (mapL TwoGroupField.const) (valuedCoefficients C w)
      (fun i => MNSeries.C (TwoGroupField.letter i)) = _
  rw [evalOverRing_valued]
  unfold twoGroupCostedPencil costedPencil
  refine Matrix.ext fun i j => ?_
  simp only [evalOverRing, evalDivisionPencil, RingHom.comp_apply, mapL_C, mapL_piPow]

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n)) {d : ℕ}

/-- The second group has the original second-chart coordinates and the fresh column entries. -/
abbrev CompletionSecond := Fin (paramCount a' z) ⊕ (LowerPos n × Fin d)

/-- The strict order on `Fin m ⊕ (LowerPos n × Fin d)` transported from a fixed enumeration. -/
noncomputable scoped instance (priority := 1500) completionSecondLT {m n d : ℕ} :
    LT (Fin m ⊕ (LowerPos n × Fin d)) :=
  ⟨fun a b => Fintype.equivFin _ a < Fintype.equivFin _ b⟩

/-- The linear order on `Fin m ⊕ (LowerPos n × Fin d)` transported from a fixed enumeration. -/
noncomputable scoped instance completionSecondOrder {m n d : ℕ} :
    LinearOrder (Fin m ⊕ (LowerPos n × Fin d)) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

/-- The transported order on `Fin m ⊕ (LowerPos n × Fin d)` is well founded. -/
noncomputable scoped instance completionSecondWellFounded {m n d : ℕ} :
    WellFoundedLT (Fin m ⊕ (LowerPos n × Fin d)) :=
  InvImage.wf (Fintype.equivFin (Fin m ⊕ (LowerPos n × Fin d))) wellFounded_lt

/-- The row order of a completed Laurent query. For zero fresh columns this can list
any row square. -/
abbrev ObservationRows := Fin (Fintype.card (AllowedPos z)) ⊕ Fin d → LowerPos n

/-- Coefficients of the weighted completed pencil in its square row order. -/
noncomputable def completionLaurCoeffs (obs : ObservationRows (d := d) z)
    (w : CompletionLetter a a' z d → ℤ) :
    Option (CompletionLetter a a' z d) →
      Matrix (CompletionColumn a a' z d) (CompletionColumn a a' z d) (Laur k) :=
  valuedCoefficients (fun l => (completedPencil a a' z d l).submatrix
    (Sum.elim Sum.inl (Sum.inr ∘ obs)) id) w

/-- Evaluating the Laurent coefficients amounts to evaluating the paper's incidence update
system on letters multiplied by their powers of the Laurent parameter. -/
theorem eval_completionLaurCoeffs (obs : ObservationRows (d := d) z)
    (w : CompletionLetter a a' z d → ℤ) (φ : Laur k →+* R)
    (X : CompletionLetter a a' z d → R) :
    evalOverRing φ (completionLaurCoeffs a a' z obs w) X =
      completedRingSquare a a' z (φ.comp MNSeries.C) (fun l => φ (piPow (w l)) * X l) obs := by
  rw [completionLaurCoeffs, evalOverRing_valued]
  rfl

/-- The weighted Laurent letters for a constant matrix substitution. -/
noncomputable def valuedTensorLetters {a₀ b₀ : ℕ} (w : CompletionLetter a a' z d → ℤ)
    (X : Fin (paramCount a z) → Matrix (Fin a₀) (Fin a₀) k)
    (Y : CompletionSecond (d := d) a' z → Matrix (Fin b₀) (Fin b₀) k) :
    CompletionLetter a a' z d → Matrix (Fin b₀ × Fin a₀) (Fin b₀ × Fin a₀) (Laur k) :=
  fun l => scalar (Fin b₀ × Fin a₀) (piPow (w l)) * tensorLetters X Y l

end Counting.OrderPrice
