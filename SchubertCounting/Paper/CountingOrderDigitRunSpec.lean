module

public import SchubertCounting.Paper.CountingOrderDigitPort
public import SchubertCounting.Paper.CountingCostedPencil
public import SchubertCounting.FPLinearAlgebra.ZModCode

/-! # Specification of the binary determinant-order run -/

@[expose] public section

namespace Counting.OrderDigitPort

open Complexity FPLinearAlgebra LinearProgramming Matrix SkewFields

/-- Zero is the constant slot. Positive slots enumerate both letter groups in order. -/
def coefficientIndex {g₁ g₂ : ℕ} : Option (Fin g₁ ⊕ Fin g₂) → ℕ :=
  fun l => l.elim 0 (fun t => (finSumFinEquiv t).val + 1)

/-- Read one binary field entry in the row-major coefficient table. -/
def coefficientWord (s : ℕ) (data : List Bool) (l i j : ℕ) : List Bool :=
  blockOf 2 (blockOf (s * s * 2) data l) (i * s + j)

/-- Every requested coefficient word denotes the corresponding characteristic-two entry. -/
def CoefficientReadback {s g₁ g₂ : ℕ}
    (C : Option (Fin g₁ ⊕ Fin g₂) → Matrix (Fin s) (Fin s) (ZMod 2))
    (data : List Bool) : Prop :=
  ∀ l i j, coefficientWord s data (coefficientIndex l) i.val j.val =
    ucode 2 (C l i j).val

/-- Every requested cost is an exact signed word of the given width. -/
def CostReadback {g₁ g₂ : ℕ} (W : ℕ) (a : Fin g₁ ⊕ Fin g₂ → ℤ) (data : List Bool) : Prop :=
  ∀ i, Fits W (a i) ∧ blockOf W data (finSumFinEquiv i).val = word W (a i)

/-- Interpret the singular flag as infinite determinant order. -/
def orderValue (data : List Bool) : WithTop ℤ :=
  readOutput data

/-- Canonical outputs have their stated determinant order whenever the finite word fits. -/
theorem orderValue_output {s W : ℕ} (d : Option ℤ)
    (h : ∀ e ∈ d, Fits (outputWidth s W) e) : orderValue (output s W d) = d :=
  output_readback d h

/-- Correctness of the binary determinant-order run for arbitrary valid input payloads. -/
def OrderSpec (run : List Bool → List Bool) : Prop :=
  ∀ {s g₁ g₂ W : ℕ}
    (C : Option (Fin g₁ ⊕ Fin g₂) → Matrix (Fin s) (Fin s) (ZMod 2))
    (a : Fin g₁ ⊕ Fin g₂ → ℤ) {coefficients costs : List Bool},
    CoefficientReadback C coefficients → CostReadback W a costs →
    orderValue (run (input s g₁ g₂ W coefficients costs)) = detOrder (twoGroupCostedPencil C a)

end Counting.OrderDigitPort
