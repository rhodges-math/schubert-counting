module

public import SchubertCounting.SkewFields.RightRank

/-! # Affine pencils over a coefficient division ring

A pencil with coefficients in a division ring acts on right column spaces. If its letters
commute with embedded coefficients, the extended column space of any right subspace maps into
the extension of the sum of its images under the coefficient matrices.
-/

@[expose] public section

namespace SkewFields

open Module MulOpposite

variable {E S ι m n : Type*} [DivisionRing E] [DivisionRing S]

/-- Embed a column over the coefficient division ring into the larger ring. -/
def mapCol (φ : E →+* S) (v : n → E) : n → S := fun i => φ (v i)

/-- The right span of a coefficient subspace in the larger division ring. -/
def extendCols (φ : E →+* S) (U : Submodule Eᵐᵒᵖ (n → E)) :
    Submodule Sᵐᵒᵖ (n → S) :=
  Submodule.span Sᵐᵒᵖ (mapCol φ '' (U : Set (n → E)))

/-- An embedded column of the coefficient subspace lies in its extension. -/
theorem mapCol_mem_extendCols (φ : E →+* S) {U : Submodule Eᵐᵒᵖ (n → E)} {v : n → E}
    (hv : v ∈ U) : mapCol φ v ∈ extendCols φ U :=
  Submodule.subset_span ⟨v, hv, rfl⟩

/-- A column in a coefficient span embeds into the span of the embedded generators. -/
theorem mapCol_mem_span (φ : E →+* S) {A : Set (n → E)} {v : n → E}
    (hv : v ∈ Submodule.span Eᵐᵒᵖ A) :
    mapCol φ v ∈ Submodule.span Sᵐᵒᵖ (mapCol φ '' A) := by
  induction hv using Submodule.span_induction with
  | mem w hw => exact Submodule.subset_span ⟨w, hw, rfl⟩
  | zero =>
    have h0 : mapCol φ (0 : n → E) = 0 := by
      ext i
      simp [mapCol]
    rw [h0]
    exact Submodule.zero_mem _
  | add w z _ _ hw hz =>
    have hadd : mapCol φ (w + z) = mapCol φ w + mapCol φ z := by
      ext i
      simp [mapCol]
    rw [hadd]
    exact Submodule.add_mem _ hw hz
  | smul c w _ hw =>
    exact (show mapCol φ (c • w) = op (φ (unop c)) • mapCol φ w by
      ext i
      simp [mapCol, smul_eq_mul_unop]) ▸ Submodule.smul_mem _ (op (φ (unop c))) hw

/-- Extending a right subspace preserves its finite dimension. -/
theorem finrank_extendCols [Fintype n] (φ : E →+* S) (U : Submodule Eᵐᵒᵖ (n → E)) :
    finrank Sᵐᵒᵖ (extendCols φ U) = finrank Eᵐᵒᵖ U := by
  let b := Module.finBasis Eᵐᵒᵖ U
  let v := fun j => (b j : n → E)
  have hv : LinearIndependent Eᵐᵒᵖ v :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype _)
  let : Module E S := Module.compHom S φ
  have hli : LinearIndependent Sᵐᵒᵖ (mapCol φ ∘ v) :=
    linearIndependent_map_of_smul_eq φ (fun _ _ => rfl) hv
  have hspan : extendCols φ U = Submodule.span Sᵐᵒᵖ (Set.range (mapCol φ ∘ v)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [Set.range_comp]
      apply mapCol_mem_span
      have hw' := Submodule.mem_map_of_mem (f := U.subtype) (b.mem_span ⟨w, hw⟩)
      rw [Submodule.map_span, ← Set.range_comp] at hw'
      change w ∈ Submodule.span Eᵐᵒᵖ (Set.range v) at hw'
      exact hw'
    · refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨v j, (b j).2, rfl⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Evaluate an affine pencil over an embedding of coefficient division rings. -/
def evalDivisionPencil [Fintype ι] (φ : E →+* S) (C : Option ι → Matrix m n E) (X : ι → S) :
    Matrix m n S :=
  fun i j => φ (C none i j) + ∑ l, φ (C (some l) i j) * X l

/-- The sum of the images of a right subspace under the coefficient matrices. -/
def divisionPencilImage [Fintype n] (C : Option ι → Matrix m n E)
    (U : Submodule Eᵐᵒᵖ (n → E)) : Submodule Eᵐᵒᵖ (m → E) :=
  ⨆ j, U.map (mulVecRight (C j))

variable [Fintype ι] [Fintype n]

/-- Applying a pencil to a coefficient column is the sum of its coefficient images times letters. -/
theorem divisionPencil_mulVec (φ : E →+* S) (C : Option ι → Matrix m n E)
    (X : ι → S) (hX : ∀ l c, Commute (X l) (φ c)) (v : n → E) :
    (evalDivisionPencil φ C X).mulVec (mapCol φ v) =
      mapCol φ ((C none).mulVec v) + ∑ l, op (X l) • mapCol φ ((C (some l)).mulVec v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, evalDivisionPencil, mapCol, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul_unop, unop_op, map_sum, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_assoc, (hX l (v j)).eq]

/-- The extended column subspace maps into the extended sum of coefficient images. -/
theorem divisionPencil_map_extend (φ : E →+* S) (C : Option ι → Matrix m n E)
    (X : ι → S) (hX : ∀ l c, Commute (X l) (φ c)) (U : Submodule Eᵐᵒᵖ (n → E)) :
    (extendCols φ U).map (mulVecRight (evalDivisionPencil φ C X)) ≤
      extendCols φ (divisionPencilImage C U) := by
  rw [extendCols, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have hm (j) : mapCol φ ((C j).mulVec v) ∈ extendCols φ (divisionPencilImage C U) :=
    mapCol_mem_extendCols φ (Submodule.mem_iSup_of_mem j ⟨v, hv, rfl⟩)
  change (evalDivisionPencil φ C X).mulVec (mapCol φ v) ∈
    extendCols φ (divisionPencilImage C U)
  rw [divisionPencil_mulVec φ C X hX]
  exact Submodule.add_mem _ (hm none)
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ (op (X l)) (hm (some l)))

/-- Any coefficient subspace gives a lower bound on the right nullity of the evaluated pencil. -/
theorem divisionPencil_nullity_ge [Fintype m] (φ : E →+* S) (C : Option ι → Matrix m n E)
    (X : ι → S) (hX : ∀ l c, Commute (X l) (φ c)) (U : Submodule Eᵐᵒᵖ (n → E)) :
    (finrank Eᵐᵒᵖ U : ℤ) - finrank Eᵐᵒᵖ (divisionPencilImage C U) ≤
      rightNullity (evalDivisionPencil φ C X) := by
  let A := evalDivisionPencil φ C X
  let N := extendCols φ U
  let f := (mulVecRight A).domRestrict N
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  have hN : finrank Sᵐᵒᵖ N = finrank Eᵐᵒᵖ U := finrank_extendCols φ U
  have himg : finrank Sᵐᵒᵖ (LinearMap.range f) ≤ finrank Eᵐᵒᵖ (divisionPencilImage C U) := by
    rw [← finrank_extendCols φ (divisionPencilImage C U), LinearMap.range_domRestrict]
    exact Submodule.finrank_mono (divisionPencil_map_extend φ C X hX U)
  have hker : finrank Sᵐᵒᵖ (LinearMap.ker f) ≤ rightNullity A := by
    let g : LinearMap.ker f →ₗ[Sᵐᵒᵖ] rightKer A :=
      (N.subtype.comp (LinearMap.ker f).subtype).codRestrict (rightKer A) fun v => by
        have h := v.2
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at h
        exact h
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun v w h => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun x : rightKer A => (x : n → S)) h))
  change (finrank Eᵐᵒᵖ U : ℤ) - finrank Eᵐᵒᵖ (divisionPencilImage C U) ≤ rightNullity A
  omega

/-- The coefficient bound is attained when the extended subspace contains the right kernel
and its image contains the extended sum of coefficient images. -/
theorem divisionPencil_nullity_eq [Fintype m] (φ : E →+* S) (C : Option ι → Matrix m n E)
    (X : ι → S) (hX : ∀ l c, Commute (X l) (φ c)) (U : Submodule Eᵐᵒᵖ (n → E))
    (hker : rightKer (evalDivisionPencil φ C X) ≤ extendCols φ U)
    (himg : extendCols φ (divisionPencilImage C U) ≤
      (extendCols φ U).map (mulVecRight (evalDivisionPencil φ C X))) :
    (rightNullity (evalDivisionPencil φ C X) : ℤ) =
      finrank Eᵐᵒᵖ U - finrank Eᵐᵒᵖ (divisionPencilImage C U) := by
  let A := evalDivisionPencil φ C X
  let N := extendCols φ U
  let f := (mulVecRight A).domRestrict N
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  have hN : finrank Sᵐᵒᵖ N = finrank Eᵐᵒᵖ U := finrank_extendCols φ U
  have hrange : finrank Sᵐᵒᵖ (LinearMap.range f) = finrank Eᵐᵒᵖ (divisionPencilImage C U) := by
    rw [← finrank_extendCols φ (divisionPencilImage C U), LinearMap.range_domRestrict,
      le_antisymm (divisionPencil_map_extend φ C X hX U) himg]
  have hk : rightNullity A ≤ finrank Sᵐᵒᵖ (LinearMap.ker f) := by
    let g : rightKer A →ₗ[Sᵐᵒᵖ] LinearMap.ker f :=
      ((rightKer A).subtype.codRestrict N fun v => hker v.2).codRestrict (LinearMap.ker f)
        fun v => by
          rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
          exact v.2
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun v w h => ?_
    exact Subtype.ext (congrArg (fun z : LinearMap.ker f => ((z : N) : n → S)) h)
  have hb := divisionPencil_nullity_ge φ C X hX U
  change (finrank Eᵐᵒᵖ U : ℤ) - finrank Eᵐᵒᵖ (divisionPencilImage C U) ≤ rightNullity A at hb
  change (rightNullity A : ℤ) = finrank Eᵐᵒᵖ U - finrank Eᵐᵒᵖ (divisionPencilImage C U)
  omega

end SkewFields
