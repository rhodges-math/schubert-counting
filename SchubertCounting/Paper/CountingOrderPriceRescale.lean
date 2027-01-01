module

public import SchubertCounting.Paper.CountingCostedPencil
public import SchubertCounting.Paper.CountingLetterRankRationalOrder
public import SchubertCounting.SkewFields.FreeExtensionScaleEquiv

/-! # Rescaling the costed letters

The one-variable determinant order is invariant under extending the coefficient
field and rescaling each free letter by a central unit. These are the operations
used to insert independent units before the Gauss specialization at a tie.
-/

@[expose] public section

namespace Counting.OrderPrice

open Matrix SkewFields

variable {k D S ι m n : Type*} [DivisionRing k] [DivisionRing D] [DivisionRing S] [Fintype ι]

/-- Applying a coefficient homomorphism commutes with the signed-cost evaluation. -/
theorem costedPencil_map (φ : k →+* D) (ψ : D →+* S) (C : Option ι → Matrix m n k)
    (w : ι → ℤ) (X : ι → D) :
    (costedPencil φ C w X).map (mapL ψ) = costedPencil (ψ.comp φ) C w (ψ ∘ X) := by
  refine Matrix.ext fun i j => ?_
  simp only [costedPencil, evalDivisionPencil, Matrix.map_apply, map_add, map_sum, map_mul,
    mapL_C, mapL_piPow, RingHom.comp_apply, Function.comp_apply]

section TwoGroups

variable {K E α β ρ : Type*} [Field K] [Field E] [Fintype α] [Fintype β] [LinearOrder α]
  [LinearOrder β] [WellFoundedLT α] [WellFoundedLT β] [Fintype ρ] [DecidableEq ρ]

omit [Fintype ρ] [DecidableEq ρ] in
/-- The costed pencil over a superset of coefficients is the image of the original one. -/
theorem twoGroupCostedPencil_extend (φ : K →+* E) (C : Option (α ⊕ β) → Matrix ρ ρ K)
    (w : α ⊕ β → ℤ) :
    twoGroupCostedPencil (fun j => (C j).map φ) w =
      (twoGroupCostedPencil C w).map (mapL (TwoGroupField.extend φ)) := by
  rw [twoGroupCostedPencil, twoGroupCostedPencil, costedPencil_map]
  refine Matrix.ext fun i j => ?_
  simp only [costedPencil, evalDivisionPencil, Matrix.map_apply, RingHom.comp_apply,
    Function.comp_apply, TwoGroupField.extend_const, TwoGroupField.extend_letter]

/-- Extending the coefficient field preserves both the finite and the singular orders. -/
theorem detOrder_twoGroupCosted_extend (φ : K →+* E)
    (C : Option (α ⊕ β) → Matrix ρ ρ K) (w : α ⊕ β → ℤ) :
    detOrder (twoGroupCostedPencil (fun j => (C j).map φ) w) =
      detOrder (twoGroupCostedPencil C w) := by
  rw [twoGroupCostedPencil_extend, detOrder_mapL]

/-- Independently inserting field units in the two letter lists preserves their costed
determinant order. The Laurent parameter is fixed. -/
theorem detOrder_twoGroupCosted_rescale
    (C : Option (α ⊕ β) → Matrix ρ ρ K) (w : α ⊕ β → ℤ) (u : α → Kˣ) (v : β → Kˣ) :
    detOrder (costedPencil TwoGroupField.const C w
      (fun j => TwoGroupField.const ((Sum.elim u v j : Kˣ) : K) * TwoGroupField.letter j)) =
      detOrder (twoGroupCostedPencil C w) := by
  let ψ := (TwoGroupField.rescale u v).toRingHom
  have hC : ψ.comp TwoGroupField.const = TwoGroupField.const :=
    RingHom.ext fun j => TwoGroupField.rescale_const u v j
  have hX : ψ ∘ (TwoGroupField.letter : α ⊕ β → TwoGroupField K α β) =
      fun j => TwoGroupField.const ((Sum.elim u v j : Kˣ) : K) * TwoGroupField.letter j := by
    funext j
    rcases j with i | j
    · exact TwoGroupField.rescale_firstLetter u v i
    · exact TwoGroupField.rescale_secondLetter u v j
  rw [← detOrder_mapL ψ (twoGroupCostedPencil C w), twoGroupCostedPencil, costedPencil_map,
    hC, hX]

/-- One may extend the coefficient field first and then insert the independent units. -/
theorem detOrder_twoGroupCosted_extend_rescale (φ : K →+* E)
    (C : Option (α ⊕ β) → Matrix ρ ρ K) (w : α ⊕ β → ℤ) (u : α → Eˣ) (v : β → Eˣ) :
    detOrder (costedPencil TwoGroupField.const (fun j => (C j).map φ) w
      (fun j => TwoGroupField.const ((Sum.elim u v j : Eˣ) : E) * TwoGroupField.letter j)) =
      detOrder (twoGroupCostedPencil C w) :=
  (detOrder_twoGroupCosted_rescale _ w u v).trans (detOrder_twoGroupCosted_extend φ C w)

end TwoGroups

end Counting.OrderPrice
