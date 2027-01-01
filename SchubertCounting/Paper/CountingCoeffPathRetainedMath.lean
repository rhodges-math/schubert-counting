module

public import SchubertCounting.Paper.CountingCoeffPathEval
public import SchubertCounting.Paper.CountingCoeffPathProjectionMaps
public import SchubertCounting.Paper.CountingRankSecondSub
public import SchubertCounting.Paper.CountingCoeffPathBasisRank

/-!
# Spanning path coordinates from the retained legal words

The returned independent words give affine paths. Containment of all
legal word values in their span implies the raw row and column relations needed
for the reduced coordinate projection.
-/

@[expose] public section

namespace Counting

open SkewFields FPLinearAlgebra SkewFP Matrix

variable {D : Type*} [DivisionRing D] {m n : ℕ}

/-- The left-linear row map has image equal to the span of the rows. -/
theorem coeffRange_vecMulLeft (M : Matrix (Fin m) (Fin n) D) :
    LinearMap.range (coeffVecMulLeft M) = Submodule.span D (Set.range M.row) := by
  have hBasis (i : Fin m) : coeffVecMulLeft M (Pi.single i 1) = M.row i := by
    funext j
    simp [coeffVecMulLeft, Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [← Finset.univ_sum_single v, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h : Pi.single i (v i) = v i • Pi.single i (1 : D) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h, map_smul, hBasis]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, hBasis i⟩

variable {F : FieldCode} {z : List Bool} {s g h d : ℕ}
  (S : LinSystem (F.K z) (Fin (g + h)) (Fin s) (Fin 1) (Fin 1))
  (w : Fin g → ℤ)

local notation "E" => SeriesField (F.K z) (Fin g) w
local notation "Alphabet" => coeffPathAlphabet h d
local notation "Path" => CoeffPathIndex (Option (Fin h)) (Fin d)

end Counting
