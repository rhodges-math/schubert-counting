module

public import SchubertCounting.Paper.CountingUniversalTupleAffineTransport

/-! # The same working-field tuple works with cyclic division coefficients -/

@[expose] public section

namespace Counting.FoldedSquareData

open Matrix Module SkewFields

attribute [local irreducible] cycS

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] {s l a m : ℕ}

local notation "D[" k "," m "]" => RationalCyclicDivision k m

private theorem affine_full_cyclic_comp
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s) (ha : a ≤ s)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) (D[K,m]))
    (hU : ∀ U : Submodule (D[K,m])ᵐᵒᵖ (Fin a → D[K,m]),
      finrank (D[K,m])ᵐᵒᵖ U ≤ finrank (D[K,m])ᵐᵒᵖ (imgSum C U)) :
    letI := rationalCyclicAlgebra M m
    IsUnit (tensMat (fun i => (C i).map
      ((rationalCyclicMap (algebraMap L M) m).comp (rationalCyclicMap (algebraMap K L) m)))
      (optLetter T.affine)) := by
  let _ := rationalCyclicAlgebra K m
  let _ := rationalCyclicAlgebra L m
  let _ := rationalCyclicAlgebra M m
  let _ := rationalCyclicAlgebraOver m (algebraMap K L)
  let _ := rationalCyclicAlgebraOver m (algebraMap L M)
  let _ : IsScalarTower K L (D[L,m]) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower L M (D[M,m]) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := rationalCyclicMap (algebraMap K L) m
  let g := rationalCyclicMap (algebraMap L M) m
  let ρ₁ := rationalCyclicMap T.σ.toRingHom m
  let ρ₂ := rationalCyclicMap T.τ.toRingHom m
  have hρ₁ : (ρ₁^[T.m + 1]) = id := by
    funext x
    rw [rationalCyclicMap_iterate m T.σ, T.σ_pow]
    change rationalCyclicMap (RingHom.id L) m x = x
    rw [rationalCyclicMap_id, RingHom.id_apply]
  have h₂ (x : D[K,m]) : ρ₂ (g (f x)) = g (f x) := calc
    _ = ρ₂ (rationalCyclicMap (algebraMap K M) m x) :=
      congrArg ρ₂ (rationalCyclicMap_tower m x)
    _ = _ := (rationalCyclicMap_fixes m T.τ x).trans (rationalCyclicMap_tower m x).symm
  exact T.affine_full_over (E₀ := D[K,m]) (E₁ := D[L,m]) (E₂ := D[M,m]) hs ha C f g
    (rationalCyclicMap_const _ m) (rationalCyclicMap_const _ m) ρ₁ ρ₂ hρ₁
    (rationalCyclicMap_const _ m) (rationalCyclicMap_const _ m)
    (rationalCyclicMap_fixes m T.σ) h₂ hU

/-- The fixed affine substitution is full over the extended cyclic coefficient model
when the coefficient matrices have no shrinking space over the working field. -/
theorem affine_full_cyclic
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s) (ha : a ≤ s)
    (C : Option (Fin l) → Matrix (Fin a) (Fin a) (D[K,m]))
    (hU : ∀ U : Submodule (D[K,m])ᵐᵒᵖ (Fin a → D[K,m]),
      finrank (D[K,m])ᵐᵒᵖ U ≤ finrank (D[K,m])ᵐᵒᵖ (imgSum C U)) :
    letI := rationalCyclicAlgebra M m
    IsUnit (tensMat (fun i => (C i).map (rationalCyclicMap (algebraMap K M) m))
      (optLetter T.affine)) := by
  rw [IsScalarTower.algebraMap_eq K L M, rationalCyclicMap_comp]
  exact affine_full_cyclic_comp T hs ha C hU

end Counting.FoldedSquareData
