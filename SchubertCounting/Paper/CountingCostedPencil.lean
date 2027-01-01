module

public import SchubertCounting.Paper.CountingIncidenceOrder
public import SchubertCounting.SkewFields.FreeExtensionMap

/-!
# Affine pencils evaluated at integer costs

The cost of a letter is inserted as a power of the central Laurent variable.
An incidence row square uses the same cost at every occurrence of its letter.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {k D ι r c : Type*} [DivisionRing k] [DivisionRing D] [Fintype ι]

/-- Evaluate an affine pencil at the given signed costs over a division ring. -/
noncomputable def costedPencil (φ : k →+* D) (C : Option ι → Matrix r c k)
    (cost : ι → ℤ) (X : ι → D) : Matrix r c (Laur D) :=
  evalDivisionPencil (MNSeries.C.comp φ) C fun i => piPow (cost i) * MNSeries.C (X i)

section TwoGroup

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  [LinearOrder I] [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]

/-- Evaluate an affine pencil at signed costs in the two-group division ring. -/
noncomputable def twoGroupCostedPencil (C : Option (I ⊕ J) → Matrix r c K)
    (cost : I ⊕ J → ℤ) : Matrix r c (Laur (TwoGroupField K I J)) :=
  costedPencil TwoGroupField.const C cost TwoGroupField.letter

end TwoGroup

namespace Incidence

open BruhatIntervals.TypeA

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)}

end Incidence

end Counting
