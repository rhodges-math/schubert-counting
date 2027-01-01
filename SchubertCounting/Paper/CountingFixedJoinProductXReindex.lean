module

public import SchubertCounting.Paper.CountingFixedJoinProductXPassive
public import SchubertCounting.Paper.CountingFixedJoinProductFactorAssembly

/-! # Reindexing first-list witnesses between passive tensor and scalar section coordinates -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix

variable {ι κ : Type*} {s hX hY : ℕ}

/-- Move the passive copies into the state index used by the exact first-list solver. -/
def passiveSectionIndex (x : JoinPoint ι) (y : JoinPoint κ) :
    (Fin s × x.Index hX) × Fin (y.size hY) ≃ Fin (s * y.size hY) × x.Index hX where
  toFun i := ((productYStateIndex y).symm (i.1.1, y.finIndex hY i.2), i.1.2)
  invFun i := (((productYStateIndex y i.1).1, i.2),
      (y.finIndex hY).symm (productYStateIndex y i.1).2)
  left_inv := by rintro ⟨⟨i, a⟩, b⟩; simp
  right_inv := by rintro ⟨i, a⟩; simp

/-- The tensor order and grouped scalar section give the same evaluated matrix. -/
theorem productXSection_reindex_eval {E : Type} [Field E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (x : JoinPoint ι) (y : JoinPoint κ) :
    (tensMat (productYCoeffs (swapProductCoeffs C) TY eY y) (joinPointTuple TX eX x)).submatrix
      (passiveSectionIndex x y) (passiveSectionIndex x y) =
      letterTensorLaur (RingHom.id E) (passiveXCoeffs C (joinPointTuple TX eX x))
        (fun l => (joinPointTuple TY eY y l).submatrix (y.finIndex hY) (y.finIndex hY)) := by
  rw [← productYCoeffs_eval, ← productLaurPencil_swap,
      ← letterTensorLaur_passiveXCoeffs C TX TY eX eY x y]
  refine Matrix.ext fun ⟨⟨i, a⟩, c⟩ ⟨⟨j, b⟩, d⟩ => ?_
  change productLaurPencil C TX TY eX eY (x, y)
      ((productYStateIndex y ((productYStateIndex y).symm (i, y.finIndex hY c))).1,
        (a, (productYStateIndex y ((productYStateIndex y).symm (i, y.finIndex hY c))).2))
      ((productYStateIndex y ((productYStateIndex y).symm (j, y.finIndex hY d))).1,
        (b, (productYStateIndex y ((productYStateIndex y).symm (j, y.finIndex hY d))).2)) =
    productLaurPencil C TX TY eX eY (x, y) (i, (a, y.finIndex hY c)) (j, (b, y.finIndex hY d))
  simp only [Equiv.apply_symm_apply]

/-- The section's passive rows agree with tensoring the original row by the passive identity. -/
theorem passiveEndpointLeft_reindex {E : Type} [Field E]
    (u : Fin s → Laur E) (x : JoinPoint ι) (y : JoinPoint κ) :
    (passiveEndpointLeft (β := x.Index hX) (fun a => productYEnd y a u)).submatrix
      (Equiv.prodCongr (Equiv.refl (x.Index hX)) (y.finIndex hY)) (passiveSectionIndex x y) =
      rankKronR (h := y.size hY) (repeatRow u) := by
  refine Matrix.ext fun ⟨a, c⟩ ⟨⟨i, b⟩, d⟩ => ?_
  change (if a = b then productYEnd y (y.finIndex hY c) u ((productYStateIndex y).symm
      (i, y.finIndex hY d)) else 0) = if c = d then (if a = b then u i else 0) else 0
  simp only [productYEnd, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq]
  by_cases hac : a = b <;> by_cases hcd : c = d <;> simp [hac, hcd, Ne.symm]

/-- The section's passive columns agree with tensoring the original column by the passive identity.
-/
theorem passiveEndpointRight_reindex {E : Type} [Field E]
    (v : Fin s → Laur E) (x : JoinPoint ι) (y : JoinPoint κ) :
    (passiveEndpointRight (β := x.Index hX) (fun a => productYEnd y a v)).submatrix
      (passiveSectionIndex x y) (Equiv.prodCongr (Equiv.refl (x.Index hX)) (y.finIndex hY)) =
      rankKronR (h := y.size hY) (repeatCol v) := by
  refine Matrix.ext fun ⟨⟨i, a⟩, c⟩ ⟨b, d⟩ => ?_
  change (if a = b then productYEnd y (y.finIndex hY d) v ((productYStateIndex y).symm
      (i, y.finIndex hY c)) else 0) = if c = d then (if a = b then v i else 0) else 0
  simp only [productYEnd, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq]
  by_cases hac : a = b <;> by_cases hcd : c = d <;> simp [hac, hcd]

end Counting.FixedJoin
