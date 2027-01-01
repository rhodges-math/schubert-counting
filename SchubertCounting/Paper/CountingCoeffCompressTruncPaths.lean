module

public import SchubertCounting.Paper.CountingCoeffCompressPathCompare
public import SchubertCounting.Paper.CountingCoeffCompressTruncTensor
public import SchubertCounting.Paper.CountingCoeffPathReduction

/-!
# Reduced coefficient systems and their paths

At a full point of the reduced Laurent pencil, the coefficient truncation can be
reduced at the same point. Its scalar paths are the degree coefficients of the
corresponding Laurent paths.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k E ι : Type*} [Field k] [DivisionRing E] [Algebra k E]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] {s h n : ℕ}

local notation "S" => MNSeries (CostGroup ι 0) E
local notation "coeffC" => (MNSeries.C : E →+* S)

/-- A full affine scalar realization with row and column path spans certified at a given
central tensor point. -/
structure ReducedAt (H : Option ι → Matrix (Fin h) (Fin h) k) (n : ℕ) where
  /-- The coefficient matrices of the affine scalar realization. -/
  coeffs : Option ι → Matrix (Fin n) (Fin n) E
  /-- The output vector of the realization. -/
  outVec : Fin n → E
  /-- The input vector of the realization. -/
  inVec : Fin n → E
  /-- The inverse of the generic pencil over the series division ring. -/
  genericInverse : Matrix (Fin n) (Fin n) S
  /-- The tensor evaluation at the central point, as a unit. -/
  pointUnit : (Matrix (Fin n × Fin h) (Fin n × Fin h) E)ˣ
  generic_inv : evalDivisionPencil coeffC coeffs magnusLetter * genericInverse = 1
  point_eq : (↑pointUnit : Matrix (Fin n × Fin h) (Fin n × Fin h) E) = tensMat coeffs H
  cols_span : pathColumns coeffs (↑pointUnit⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) inVec = ⊤
  rows_span : pathRows coeffs (↑pointUnit⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E) outVec = ⊤

variable {H : Option ι → Matrix (Fin h) (Fin h) k}

/-- The scalar output viewed as a one-entry matrix over the ambient series division ring. -/
noncomputable def ReducedAt.output (D : ReducedAt (E := E) H n) : Matrix Unit Unit S :=
  (replicateRow Unit D.outVec).map coeffC * D.genericInverse *
    (replicateCol Unit D.inVec).map coeffC

/-- A scalar path value at the chosen point. -/
def ReducedAt.pathValue (D : ReducedAt (E := E) H n) (a b : Fin h)
    (es : List (Option ι × Fin h × Fin h)) : E :=
  affinePathValue D.coeffs (↑D.pointUnit⁻¹ : Matrix (Fin n × Fin h) (Fin n × Fin h) E)
    D.outVec D.inVec a es b

end Counting
