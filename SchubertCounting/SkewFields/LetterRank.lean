module

public import SchubertCounting.SkewFields.DivisionPencil
public import SchubertCounting.SkewFields.Deletion

/-! # The affine rank formula from free-letter coefficients

The kernel of the evaluated pencil lies in the extended span of its word coefficients.
Deleting a final letter places each nonconstant coefficient image of that span in the
image of the evaluated pencil. This argument applies to ordinary group series and to
word coefficients taken degree by degree in an outer Laurent series.
-/

@[expose] public section

namespace SkewFields

open Module MulOpposite

variable {E S ι G : Type*} [DivisionRing E] [DivisionRing S] [Group G] [DecidableEq ι]

/-- Additive word coefficients and final-letter deletion in the two series configurations
of the affine rank formula. -/
structure LetterCoefficients (φ : E →+* S) (P : FreeProj ι G) (word : G →* S) where
  /-- The coefficient of a prescribed group word. -/
  coeff : G → S →+ E
  /-- Retain words ending in the letter and delete that letter. -/
  del : ι → S →+ S
  /-- Coefficients determine the series. -/
  ext : ∀ {f h}, (∀ g, coeff g f = coeff g h) → f = h
  /-- Taking a word coefficient commutes with multiplication by an embedded coefficient. -/
  coeff_left : ∀ g c f, coeff g (φ c * f) = c * coeff g f
  /-- Right multiplication by a word translates the coefficient index. -/
  coeff_word : ∀ g h f, coeff g (f * word h) = coeff (g * h⁻¹) f
  /-- The coefficient of a deleted series is zero if the deletion would cancel a letter. -/
  coeff_del : ∀ g i f, coeff g (del i f) =
    if EndsIn P g (letterInv (i, true)) then 0 else coeff (g * P.letter (i, true)) f
  /-- Deletion commutes with left multiplication by an embedded coefficient. -/
  del_left : ∀ i c f, del i (φ c * f) = φ c * del i f
  /-- The empty-word correction to deleting after a positive letter is prepended. -/
  del_letter : ∀ i j f,
    del i (word (P.letter (j, true)) * f) =
      word (P.letter (j, true)) * del i f + if j = i then φ (coeff 1 f) else 0
  /-- The new letters commute with the embedded coefficient division ring. -/
  commute : ∀ i c, Commute (word (P.letter (i, true))) (φ c)

namespace LetterCoefficients

variable {φ : E →+* S} {P : FreeProj ι G} {word : G →* S}
variable (F : LetterCoefficients φ P word)
variable {m n : Type*} [Fintype ι] [Fintype n]

/-- Word coefficients applied coordinatewise to a column. -/
def colCoeff {m : Type*} (g : G) (v : m → S) : m → E := fun i => F.coeff g (v i)

/-- Delete the final letter from each coordinate of a column. -/
def colDel {m : Type*} (j : ι) (v : m → S) : m → S := fun i => F.del j (v i)

/-- The given pencil evaluated at the positive free generators. -/
def pencil (_coefficients : LetterCoefficients φ P word) (C : Option ι → Matrix m n E) :
    Matrix m n S :=
  evalDivisionPencil φ C (fun j => word (P.letter (j, true)))

/-- Deletion changes a pencil application by one coefficient image of the empty-word column. -/
theorem colDel_pencil (C : Option ι → Matrix m n E) (i : ι) (v : n → S) :
    F.colDel i ((F.pencil C).mulVec v) =
      (F.pencil C).mulVec (F.colDel i v) + mapCol φ ((C (some i)).mulVec (F.colCoeff 1 v)) := by
  funext x
  simp only [pencil, colDel, colCoeff, Matrix.mulVec, dotProduct, evalDivisionPencil,
    mapCol, Pi.add_apply, map_sum, map_add, map_mul, add_mul, Finset.sum_mul, mul_assoc,
    F.del_left, F.del_letter, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel_nf

/-- The right span of the empty-word column coefficients of right-kernel vectors. -/
def coeffSpace (C : Option ι → Matrix m n E) : Submodule Eᵐᵒᵖ (n → E) :=
  Submodule.span Eᵐᵒᵖ {v | ∃ f ∈ rightKer (F.pencil C), F.colCoeff 1 f = v}

/-- A word coefficient of a kernel column occurs as an empty coefficient after translation. -/
theorem colCoeff_mem_coeffSpace {C : Option ι → Matrix m n E} {v : n → S}
    (hv : v ∈ rightKer (F.pencil C)) (g : G) : F.colCoeff g v ∈ F.coeffSpace C := by
  refine Submodule.subset_span ⟨op (word g⁻¹) • v, (rightKer _).smul_mem _ hv, ?_⟩
  funext i
  simp only [colCoeff, Pi.smul_apply, smul_eq_mul_unop, unop_op, F.coeff_word, one_mul, inv_inv]

omit [Fintype ι] in
/-- A column whose word coefficients lie in a coefficient subspace lies in its extension. -/
theorem mem_extendCols {U : Submodule Eᵐᵒᵖ (n → E)} {v : n → S}
    (hv : ∀ g, F.colCoeff g v ∈ U) : v ∈ extendCols φ U := by
  classical
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let b := Module.finBasis Eᵐᵒᵖ U
  let c := fun j => (b.coord j).comp p
  let y := fun j => ∑ x, φ (unop (c j (Pi.single x 1))) * v x
  have hy (g : G) (j : Fin (finrank Eᵐᵒᵖ U)) :
      F.coeff g (y j) = unop (c j (F.colCoeff g v)) := by
    have hv' : ∑ x, op (F.coeff g (v x)) • Pi.single x (1 : E) = F.colCoeff g v := by
      funext i
      simp [colCoeff, smul_eq_mul_unop, Pi.single_apply]
    conv_rhs => rw [← hv']
    simp only [y, map_sum, F.coeff_left, map_smul, smul_eq_mul, Finset.unop_sum,
      unop_mul, unop_op]
  have heq : v = ∑ j, op (y j) • mapCol φ (b j : n → E) := by
    funext i
    apply F.ext
    intro g
    rw [Finset.sum_apply, map_sum]
    simp only [Pi.smul_apply, smul_eq_mul_unop, unop_op, mapCol, F.coeff_left, hy]
    have hp' : p (F.colCoeff g v) = ⟨F.colCoeff g v, hv g⟩ := by
      have he := DFunLike.congr_fun hp ⟨F.colCoeff g v, hv g⟩
      exact he
    simpa only [c, LinearMap.comp_apply, hp', Basis.coord_apply, Submodule.coe_sum,
      Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul_unop, colCoeff]
      using (congrArg (fun w : U => (w : n → E) i) (b.sum_repr ⟨F.colCoeff g v, hv g⟩)).symm
  rw [heq]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (mapCol_mem_extendCols φ (b j).2)

/-- Deleting a letter from a right-kernel vector keeps it in the extended coefficient space. -/
theorem colDel_mem_extendCols {C : Option ι → Matrix m n E} {v : n → S}
    (hv : v ∈ rightKer (F.pencil C)) (i : ι) : F.colDel i v ∈ extendCols φ (F.coeffSpace C) := by
  apply F.mem_extendCols
  intro g
  have hc : F.colCoeff g (F.colDel i v) =
      if EndsIn P g (letterInv (i, true)) then 0 else F.colCoeff (g * P.letter (i, true)) v := by
    funext x
    rw [colCoeff, colDel, F.coeff_del]
    split_ifs <;> rfl
  rw [hc]
  split_ifs
  · exact Submodule.zero_mem _
  · exact F.colCoeff_mem_coeffSpace hv _

/-- The coefficient columns whose embeddings belong to a right subspace. -/
def preimageCols (φ : E →+* S) (M : Submodule Sᵐᵒᵖ (m → S)) :
    Submodule Eᵐᵒᵖ (m → E) where
  carrier := {v | mapCol φ v ∈ M}
  zero_mem' := by
    change mapCol φ (0 : m → E) ∈ M
    have hzero : mapCol φ (0 : m → E) = 0 := by
      funext i
      simp [mapCol]
    rw [hzero]
    exact M.zero_mem
  add_mem' := by
    intro v w hv hw
    change mapCol φ v ∈ M at hv
    change mapCol φ w ∈ M at hw
    change mapCol φ (v + w) ∈ M
    have hadd : mapCol φ (v + w) = mapCol φ v + mapCol φ w := by
      funext i
      simp [mapCol]
    rw [hadd]
    exact M.add_mem hv hw
  smul_mem' := by
    intro c v hv
    change mapCol φ v ∈ M at hv
    change mapCol φ (c • v) ∈ M
    have hmul : mapCol φ (c • v) = op (φ (unop c)) • mapCol φ v := by
      funext i
      simp [mapCol, smul_eq_mul_unop]
    rw [hmul]
    exact M.smul_mem _ hv

/-- Each coefficient image of the kernel coefficient space lies in the image of its extension. -/
theorem extend_pencilImage_le (C : Option ι → Matrix m n E) :
    extendCols φ (divisionPencilImage C (F.coeffSpace C)) ≤
      (extendCols φ (F.coeffSpace C)).map (mulVecRight (F.pencil C)) := by
  generalize hM : (extendCols φ (F.coeffSpace C)).map (mulVecRight (F.pencil C)) = M
  have hsome (i : ι) : F.coeffSpace C ≤ (preimageCols φ M).comap (mulVecRight (C (some i))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    have h := F.colDel_pencil C i v
    rw [mem_rightKer.mp hv] at h
    have hzero : F.colDel i (0 : m → S) = 0 := by
      funext x
      exact (F.del i).map_zero
    rw [hzero] at h
    have heq : mapCol φ ((C (some i)).mulVec (F.colCoeff 1 v)) =
        -(F.pencil C).mulVec (F.colDel i v) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h]
    change mapCol φ ((C (some i)).mulVec (F.colCoeff 1 v)) ∈ M
    rw [heq, ← hM]
    exact Submodule.neg_mem _ ⟨_, F.colDel_mem_extendCols hv i, rfl⟩
  have hnone : F.coeffSpace C ≤ (preimageCols φ M).comap (mulVecRight (C none)) := by
    intro v hv
    have hv' : (F.pencil C).mulVec (mapCol φ v) ∈ M := by
      rw [← hM]
      exact ⟨_, mapCol_mem_extendCols φ hv, rfl⟩
    have hsum : (∑ i, op (word (P.letter (i, true))) • mapCol φ ((C (some i)).mulVec v)) ∈ M :=
      Submodule.sum_mem _ fun i _ => M.smul_mem _ (hsome i hv)
    rw [pencil, divisionPencil_mulVec φ C _ F.commute] at hv'
    change mapCol φ ((C none).mulVec v) ∈ M
    simpa only [add_sub_cancel_right] using M.sub_mem hv' hsum
  have hle : divisionPencilImage C (F.coeffSpace C) ≤ preimageCols φ M :=
    iSup_le fun j => Submodule.map_le_iff_le_comap.mpr (by
      cases j with
      | none => exact hnone
      | some i => exact hsome i)
  rw [extendCols, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact hle hv

/-- The affine pencil's nullity is the maximum coefficient defect. -/
theorem isGreatest_nullity [Fintype m] (C : Option ι → Matrix m n E) :
    IsGreatest {d : ℤ | ∃ U : Submodule Eᵐᵒᵖ (n → E),
      d = finrank Eᵐᵒᵖ U - finrank Eᵐᵒᵖ (divisionPencilImage C U)}
      (rightNullity (F.pencil C)) := by
  refine ⟨⟨F.coeffSpace C, ?_⟩, ?_⟩
  · exact divisionPencil_nullity_eq φ C _ F.commute (F.coeffSpace C)
      (fun _ hv => F.mem_extendCols (fun g => F.colCoeff_mem_coeffSpace hv g))
      (F.extend_pencilImage_le C)
  · rintro _ ⟨U, rfl⟩
    exact divisionPencil_nullity_ge φ C _ F.commute U

end LetterCoefficients

end SkewFields
