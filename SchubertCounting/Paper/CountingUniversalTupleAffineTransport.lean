module

public import SchubertCounting.Paper.CountingUniversalTupleCyclicCoeffs

/-! # Coefficient transport for the fixed affine tuple -/

@[expose] public section

namespace Counting.FoldedSquareData

open Matrix Module SkewFields

variable {K L M E₀ E₁ E₂ : Type*} [Field K] [Field L] [Field M]
  [DivisionRing E₀] [DivisionRing E₁] [DivisionRing E₂] [Algebra K L] [Algebra K M]
  [Algebra L M] [IsScalarTower K L M] [Algebra K E₀] [Algebra K E₁] [Algebra L E₁]
  [Algebra L E₂] [Algebra M E₂] [IsScalarTower K L E₁] [IsScalarTower L M E₂] {a s l : ℕ}

/-- Over a compatible coefficient tower, the fixed affine tuple is full whenever
the original affine coefficients have no shrinking right space. -/
theorem affine_full_over
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s) (ha : a ≤ s)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) E₀) (f : E₀ →+* E₁) (g : E₁ →+* E₂)
    (hf : ∀ x, f (algebraMap K E₀ x) = algebraMap K E₁ x)
    (hg : ∀ x, g (algebraMap L E₁ x) = algebraMap L E₂ x)
    (ρ₁ : E₁ →+* E₁) (ρ₂ : E₂ →+* E₂)
    (hρ₁ : (ρ₁^[T.m + 1]) = id)
    (hφ₁ : ∀ x, ρ₁ (algebraMap L E₁ x) = algebraMap L E₁ (T.σ x))
    (hφ₂ : ∀ x, ρ₂ (algebraMap M E₂ x) = algebraMap M E₂ (T.τ x))
    (h₁ : ∀ x, ρ₁ (f x) = f x) (h₂ : ∀ x, ρ₂ (g (f x)) = g (f x))
    (hU : ∀ U : Submodule E₀ᵐᵒᵖ (Fin a → E₀),
      finrank E₀ᵐᵒᵖ U ≤ finrank E₀ᵐᵒᵖ (imgSum C U)) :
    IsUnit (tensMat (fun i => (C i).map (g.comp f)) (optLetter T.affine)) := by
  apply T.affine_full hs
  rw [foldedHomCoeffs_map]
  apply T.homogeneous_full (Nat.succ_pos l) ha _ f g hf hg ρ₁ ρ₂ hρ₁ hφ₁ hφ₂ h₁ h₂
  intro U
  rw [foldedHomCoeffs_imgSum]
  exact hU U

end Counting.FoldedSquareData
