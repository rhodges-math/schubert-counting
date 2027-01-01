module

public import SchubertCounting.Paper.CountingFixedJoinProductScalarModel

/-! # Constant initialization and the row-border test -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E] {ι : Type*} {m n : Type*}

/-- Embed an affine coefficient family as constant Laurent series. -/
def constantLaurentCoeffs (C : Option ι → Matrix m n E) : Option ι → Matrix m n (Laur E) :=
  fun l => (C l).map MNSeries.C

namespace ProductScalarModel

variable {D S ι κ : Type} [DivisionRing D] [Field S] [Algebra E D] [DecidableEq E]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype κ] [LinearOrder κ] [WellFoundedLT κ]
  {s hX hY h t : ℕ}

variable (M : ProductScalarModel E D S ι κ s hX hY h)

local notation "base" => ((JoinPoint.base, JoinPoint.base) : JoinPoint ι × JoinPoint κ)
local notation "G" => MNSeries (CostGroup ι 0) D
local notation "C₀" => constantLaurentCoeffs

/-- The executable fullness test at constant coefficients applies to the
intrinsic pencil, for the square and all single-row borders. -/
theorem constantTest (C : Option (ι ⊕ κ) → Matrix (Fin t) (Fin t) E) (ht : t ≤ s + 1) :
    productBaseFull C M.TX M.TY M.eX M.eY = true ↔ IsUnit (M.square (C₀ C)) := by
  rw [productBaseFull_eq_true, ← M.base_unit _ ht]
  change _ ↔ IsUnit (productLaurPencil (fun l => (C l).map MNSeries.C) M.TX M.TY M.eX M.eY base)
  rw [productLaurPencil_constants]
  exact (SkewFields.isUnit_map_iff (MNSeries.C : E →+* Laur E) _).symm

omit [DecidableEq E] in
private theorem activeBorder
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E) (u v : Fin s → E) :
    let e : Fin s ⊕ Unit ≃ Fin (s + 1) :=
      (Equiv.sumCongr (Equiv.refl (Fin s)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
    let β : E →+* Laur G :=
        (mapL (MNSeries.C : D →+* G)).comp ((mapL (algebraMap E D)).comp MNSeries.C)
    (M.square (C₀ (productOrderBorder C u v))).submatrix e e =
      fromBlocks (M.square (C₀ C)) ((replicateCol Unit v).map β)
        ((replicateRow Unit u).map β) 0 := by
  dsimp only
  let r := Equiv.sumCongr (Equiv.refl (Fin s)) (Equiv.ofUnique Unit (Fin 1))
  let e : Fin s ⊕ Unit ≃ Fin (s + 1) := r.trans finSumFinEquiv
  have he (i : Fin s ⊕ Unit) : finSumFinEquiv.symm (e i) = r i :=
    Equiv.symm_apply_apply _ _
  change (M.square (C₀ (productOrderBorder C u v))).submatrix e e = _
  refine Matrix.ext fun i j => ?_
  cases i <;> cases j <;>
    simp [ProductScalarModel.square, letterPencilLaur, activeXCoeffs, evalDivisionPencil,
      constantLaurentCoeffs, productOrderBorder, he, r]

/-- When the original square is full, the ordinary border tests whether the
intrinsic zero-cost scalar is nonzero. -/
theorem borderTest
    (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E) (u v : Fin s → E)
    (J : (Matrix (Fin s) (Fin s) (Laur G))ˣ) (hJ : J.val = M.square (C₀ C)) :
    productBaseFull (productOrderBorder C u v) M.TX M.TY M.eX M.eY = true ↔
      M.output (C₀ C) (MNSeries.C ∘ u) (MNSeries.C ∘ v) base ≠ 0 := by
  let uD := mapL (algebraMap E D) ∘ MNSeries.C ∘ u
  let vD := mapL (algebraMap E D) ∘ MNSeries.C ∘ v
  let inc := mapL (MNSeries.C : D →+* G)
  let U : Matrix Unit (Fin s) (Laur G) := (replicateRow Unit uD).map inc
  let V : Matrix (Fin s) Unit (Laur G) := (replicateCol Unit vD).map inc
  let B := M.square (C₀ (productOrderBorder C u v))
  let e : Fin s ⊕ Unit ≃ Fin (s + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin s)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  have hB : B.submatrix e e = fromBlocks J.val V U 0 := by
    rw [hJ]
    exact M.activeBorder C u v
  obtain ⟨d, hd⟩ := exists_isOrdDet J.isUnit
  have hDet : detOrder B = (d : WithTop ℤ) + detOrder (U * (J⁻¹).val * V) := by
    rw [← detOrder_submatrix_equiv B e, hB, detOrder_inverse_border J hd]
  let W := U * (J⁻¹).val * V
  have hw : IsUnit W ↔ W () () ≠ 0 := by
    have he : W = Matrix.scalar Unit (W () ()) := by
      refine Matrix.ext fun ⟨⟩ ⟨⟩ => ?_
      simp [Matrix.scalar, Matrix.diagonal]
    constructor
    · intro hf hz
      have hZ : W = 0 := by rw [he, hz, map_zero]
      exact not_isUnit_zero (hZ ▸ hf)
    · intro hf
      rw [he]
      exact (isUnit_iff_ne_zero.mpr hf).map (Matrix.scalar Unit)
  have hf : IsUnit B ↔ genericScalarOutput J uD vD ≠ 0 := by
    rw [← not_iff_not, ← detOrder_eq_top_iff, hDet]
    change (d : WithTop ℤ) + detOrder W = ⊤ ↔ ¬ (W () () ≠ 0)
    rw [WithTop.add_eq_top, or_iff_right WithTop.coe_ne_top, detOrder_eq_top_iff, hw]
  exact (M.constantTest _ le_rfl).trans (hf.trans (not_congr (M.base_zero_iff _ _ _ J hJ)).symm)

/-- The initial stored tables are the exact constant substitution outputs. -/
theorem initial_represents (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E) (u v : Fin s → E)
    (hC : IsUnit (M.square (C₀ C))) :
    (productOrderInitial C M.TX M.TY M.eX M.eY u v (2 * hX * s)).Represents 0
      (M.output (C₀ C) (MNSeries.C ∘ u) (MNSeries.C ∘ v)) := by
  have he (p : JoinPoint ι × JoinPoint κ) :
      M.output (C₀ C) (MNSeries.C ∘ u) (MNSeries.C ∘ v) p =
        (productZeroOutput C M.TX M.TY M.eX M.eY u v p).map MNSeries.C := by
    apply productLaurOutput_constants
    apply (SkewFields.isUnit_map_iff (MNSeries.C : E →+* Laur E) _).mp
    rw [← productLaurPencil_constants]
    exact M.pointUnit _ hC p
  exact (funext he).symm ▸ productOrderInitial_represents C M.TX M.TY M.eX M.eY u v _

/-- A nonzero constant output attains order zero. -/
theorem initial_order (C : Option (ι ⊕ κ) → Matrix (Fin s) (Fin s) E) (u v : Fin s → E)
    (hC : IsUnit (M.square (C₀ C)))
    (hO : M.output (C₀ C) (MNSeries.C ∘ u) (MNSeries.C ∘ v) base ≠ 0) :
    ProductHasOrder (M.output (C₀ C) (MNSeries.C ∘ u) (MNSeries.C ∘ v)) 0 := by
  let O := M.output (C₀ C) (MNSeries.C ∘ u) (MNSeries.C ∘ v)
  have he (p : JoinPoint ι × JoinPoint κ) :
      O p = (productZeroOutput C M.TX M.TY M.eX M.eY u v p).map MNSeries.C := by
    apply productLaurOutput_constants
    apply (SkewFields.isUnit_map_iff (MNSeries.C : E →+* Laur E) _).mp
    rw [← productLaurPencil_constants]
    exact M.pointUnit _ hC p
  refine ⟨?_, ?_⟩
  · intro p i j
    change IsIntL (piPow (-(0 : ℤ)) * O p i j)
    rw [he, neg_zero, piPow_zero, one_mul]
    exact isIntL_C _
  · change ∃ i j, coeffL (O base i j) 0 ≠ 0
    by_contra hn
    push Not at hn
    apply hO
    change O base = 0
    refine Matrix.ext fun i j => ?_
    have hz := hn i j
    rw [he, Matrix.map_apply, coeffL_C, ite_eq_left rfl] at hz
    rw [he, Matrix.map_apply, hz, map_zero, Matrix.zero_apply]

end ProductScalarModel

end Counting.FixedJoin
