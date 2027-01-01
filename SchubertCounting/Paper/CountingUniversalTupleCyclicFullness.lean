module

public import SchubertCounting.Paper.CountingUniversalTupleCyclicAffine
public import SchubertCounting.Paper.CountingUniversalTupleSplitBasis
public import SchubertCounting.Paper.CountingUniversalTupleSplitTransport
public import SchubertCounting.Paper.CountingUniversalTupleSplitIff

/-! # The fixed tuple preserves fullness in the split cyclic model -/

@[expose] public section

namespace Counting

open SkewFields Matrix Module

attribute [local irreducible] cycS

noncomputable section

variable {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower k K M] [IsScalarTower K L M]
  [Fintype k] [Finite M] {a h l d s m : ℕ}

local notation "D[" k "," m "]" => RationalCyclicDivision k m
local notation "ρ[" k "," m "]" => rationalCyclicSplit k m
local notation "c[" k "," m "]" => rationalSplitConst k m
local notation "φ[" f "," m "]" => mapL (rationalVarMap f (Fin (m + 1)))

omit [Fintype k] [Finite M] in
private theorem foldedCyclic_twistFull (C : Option (Fin l) → Matrix (Fin a) (Fin a) (D[k,m]))
    (Y : Fin l → Matrix (Fin h) (Fin h) M) (σ : M ≃ₐ[k] M)
    (hY : letI := rationalCyclicAlgebra M m
      IsUnit (tensMat (fun i => (C i).map (rationalCyclicMap (algebraMap k M) m)) (optLetter Y))) :
    IsUnit (divisionPencilTensor (φ[algebraMap k M,m])
      (fun i => FixedJoin.splitCoeffs (ρ[k,m]) (C i))
      (optLetter (fun i => (Y i).map ((c[M,m]).comp σ.toRingHom)))) := by
  let _ := rationalCyclicAlgebra M m
  exact foldedSplit_twisted_full (rationalCyclicMap (algebraMap k M) m)
    (rationalCyclicMap σ.toRingHom m) σ (rationalCyclicMap_fixes m σ)
    (rationalCyclicMap_const σ.toRingHom m) (ρ[k,m]) (ρ[M,m]) (φ[algebraMap k M,m])
    (rationalCyclicMap_split _ m) (c[M,m]) (rationalCyclicConst_split m) C Y hY

omit [Fintype k] [Finite M] in
/-- Descending the affine tuple gives the corresponding full split tensor over the base field. -/
theorem foldedCyclic_regularFull (b : Basis (Fin (d + 1)) k M) (σ : M ≃ₐ[k] M)
    (hσ : orderOf σ = d + 1) (C : Option (Fin l) → Matrix (Fin a) (Fin a) (D[k,m]))
    (Y : Fin l → Matrix (Fin h) (Fin h) M)
    (hY : letI := rationalCyclicAlgebra M m
      IsUnit (tensMat (fun i => (C i).map (rationalCyclicMap (algebraMap k M) m)) (optLetter Y))) :
    IsUnit (divisionPencilTensor (RingHom.id _) (fun i => FixedJoin.splitCoeffs (ρ[k,m]) (C i))
      (optLetter (fun j => (regularSubMatrix b (Y j)).map (c[k,m])))) :=
  foldedRegular_split_full b σ hσ (c[k,m]) (c[M,m]) (φ[algebraMap k M,m])
    (rationalSplitMap_const _ _)
    (fun i => FixedJoin.splitCoeffs (ρ[k,m]) (C i)) Y fun u =>
      foldedCyclic_twistFull C Y (σ ^ u.val) hY

/-- The affine tuple has the certificate needed for all split pencils of the same size bound. -/
theorem FoldedSquareData.split_preservesFullness_cyclic
    (T : FoldedSquareData (K := K) (L := L) (M := M) s (l + 1)) (hs : 1 ≤ s)
    (b : Basis (Fin (d + 1)) k M) :
    FixedJoin.SplitPreservesFullness (ρ[k,m])
      (optLetter (fun j => (regularSubMatrix b (T.affine j)).map (c[k,m]))) s := by
  intro a ha C hC
  let f := rationalCyclicMap (algebraMap k K) m
  let C' := fun i => (C i).map f
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k M
  have hσ : orderOf σ = d + 1 := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, Module.finrank_eq_card_basis b,
      Fintype.card_fin]
  have hU := foldedNoShrink_magnus C' (foldedMap_magnus_full f C hC)
  have hh := T.affine_full_cyclic hs ha C' hU
  apply foldedCyclic_regularFull b σ hσ C T.affine
  rw [IsScalarTower.algebraMap_eq k K M, rationalCyclicMap_comp]
  simpa only [C', f, Matrix.map_map, RingHom.coe_comp] using hh

end
end Counting
