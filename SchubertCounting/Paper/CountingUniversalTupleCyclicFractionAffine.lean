module

public import SchubertCounting.Paper.CountingUniversalTupleCyclicFractionAlgebra
public import SchubertCounting.Paper.CountingUniversalTupleAffineTransport

/-! # Fullness over the cyclic coefficient ring with central rational variables -/

@[expose] public section

namespace Counting

open CentralMultivar

noncomputable section

variable {k K : Type*} [Field k] [Field K] {ι : Type*} [Fintype ι]

/-- Use the fraction division ring through its coefficient type before specialization. -/
@[instance_reducible] def foldedFractionDivisionRing (D ι : Type*) [DivisionRing D]
    [Fintype ι] : DivisionRing (Frac D ι) := inferInstance

/-- The ground algebra of a cyclic coefficient ring survives adjoining rational variables. -/
@[instance_reducible] def foldedCyclicFractionAlgebra (k : Type*) [Field k] (m : ℕ) :
    Algebra k (Frac (RationalCyclicDivision k m) ι) :=
  letI := rationalCyclicAlgebra k m
  foldedFractionAlgebra

/-- Restrict the coefficient algebra to the given subfield of the ground field. -/
@[instance_reducible] def foldedCyclicFractionAlgebraOver (f : k →+* K) (m : ℕ) :
    Algebra k (Frac (RationalCyclicDivision K m) ι) :=
  letI := rationalCyclicAlgebraOver m f
  foldedFractionAlgebra

end
end Counting

namespace Counting.FoldedSquareData

open Matrix Module SkewFields CentralMultivar

attribute [local irreducible] cycS

noncomputable section

private local instance cyclicFractionDivisionRing (k ι : Type*) [Field k] [Fintype ι]
    (m : ℕ) : DivisionRing (Frac (RationalCyclicDivision k m) ι) :=
  foldedFractionDivisionRing (RationalCyclicDivision k m) ι

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] {s l a m : ℕ} {ι : Type*}
    [Fintype ι]

local notation "D[" k "," m "]" => Frac (RationalCyclicDivision k m) ι

private theorem affine_full_cyclic_fraction_comp
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s) (ha : a ≤ s)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) (D[K,m]))
    (hU : ∀ U : Submodule (D[K,m])ᵐᵒᵖ (Fin a → D[K,m]),
      finrank (D[K,m])ᵐᵒᵖ U ≤ finrank (D[K,m])ᵐᵒᵖ (imgSum C U)) :
    letI := foldedCyclicFractionAlgebra (ι := ι) M m
    IsUnit (tensMat (fun i => (C i).map
      ((foldedCyclicFractionMap (algebraMap L M) m).comp
        (foldedCyclicFractionMap (algebraMap K L) m)))
      (optLetter T.affine)) := by
  let _ := foldedCyclicFractionAlgebra (ι := ι) K m
  let _ := foldedCyclicFractionAlgebra (ι := ι) L m
  let _ := foldedCyclicFractionAlgebra (ι := ι) M m
  let _ := foldedCyclicFractionAlgebraOver (ι := ι) (algebraMap K L) m
  let _ := foldedCyclicFractionAlgebraOver (ι := ι) (algebraMap L M) m
  let _ : IsScalarTower K L (D[L,m]) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower L M (D[M,m]) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := foldedCyclicFractionMap (ι := ι) (algebraMap K L) m
  let g := foldedCyclicFractionMap (ι := ι) (algebraMap L M) m
  let ρ₁ := foldedCyclicFractionMap (ι := ι) T.σ.toRingHom m
  let ρ₂ := foldedCyclicFractionMap (ι := ι) T.τ.toRingHom m
  have hρ₁ : (ρ₁^[T.m + 1]) = id := by
    funext x
    rw [foldedCyclicFractionMap_iterate m T.σ, T.σ_pow]
    change foldedCyclicFractionMap (RingHom.id L) m x = x
    rw [foldedCyclicFractionMap_id, RingHom.id_apply]
  have h₂ (x : D[K,m]) : ρ₂ (g (f x)) = g (f x) := calc
    _ = ρ₂ (foldedCyclicFractionMap (algebraMap K M) m x) :=
      congrArg ρ₂ (foldedCyclicFractionMap_tower m x)
    _ = _ := (foldedCyclicFractionMap_fixes m T.τ x).trans (foldedCyclicFractionMap_tower m x).symm
  exact T.affine_full_over (E₀ := D[K,m]) (E₁ := D[L,m]) (E₂ := D[M,m]) hs ha C f g
    (foldedCyclicFractionMap_const _ m) (foldedCyclicFractionMap_const _ m) ρ₁ ρ₂ hρ₁
    (foldedCyclicFractionMap_const _ m) (foldedCyclicFractionMap_const _ m)
    (foldedCyclicFractionMap_fixes m T.σ) h₂ hU

/-- The fixed affine substitution is full over the extended cyclic coefficient model
when the coefficient matrices have no shrinking space over the working field. -/
theorem affine_full_cyclic_fraction
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s) (ha : a ≤ s)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) (D[K,m]))
    (hU : ∀ U : Submodule (D[K,m])ᵐᵒᵖ (Fin a → D[K,m]),
      finrank (D[K,m])ᵐᵒᵖ U ≤ finrank (D[K,m])ᵐᵒᵖ (imgSum C U)) :
    letI := foldedCyclicFractionAlgebra (ι := ι) M m
    IsUnit (tensMat (fun i => (C i).map (foldedCyclicFractionMap (algebraMap K M) m))
      (optLetter T.affine)) := by
  rw [IsScalarTower.algebraMap_eq K L M, foldedCyclicFractionMap_comp]
  exact affine_full_cyclic_fraction_comp T hs ha C hU

end
end Counting.FoldedSquareData
