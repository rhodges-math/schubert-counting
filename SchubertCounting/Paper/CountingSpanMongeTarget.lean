module

public import SchubertCounting.Paper.CountingSpanInsertionFull
public import SchubertCounting.Paper.CountingSpanNormalize
public import SchubertCounting.Paper.CountingSpanInsertionWeight
public import SchubertCounting.Paper.CountingSpanChartForms
public import SchubertCounting.Paper.CountingSpanChartAppendDiag

/-! # The full-rank tensor of a lower Monge target -/

@[expose] public section

namespace Counting

open Matrix BruhatIntervals BruhatIntervals.TypeA
open scoped TensorProduct

variable {n : ℕ} {K Γ V : Type*} [DivisionRing K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [AddCommGroup V] [Module ℚ V]

/-- The all-omission chart word starts and ends at the identity lower permutation. -/
theorem all_stay_valid (w : List (Fin (n - 1))) :
    DeodharValid (1 : Equiv.Perm (Fin n)) w (List.replicate w.length .stay) := by
  induction w with
  | nil => trivial
  | cons i w ih =>
    exact ⟨by simp [letterLeft, letterRight, Fin.lt_def], ih⟩

/-- A word of all omissions selects no exchanges. -/
theorem all_stay_perm (w : List (Fin (n - 1))) :
    deodharPerm (n := n) w (List.replicate w.length .stay) = 1 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [Module ℚ V] in
/-- The row differences after normalization are exactly the strict lower insertion values. -/
theorem insertionWeight_normalized_difference (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {g : Matrix (Fin n) (Fin n) K} (hnz : ∀ i j, j ≤ i → g i j ≠ 0)
    {e : LowerPos n} (he : e.col < e.row) :
    ψ (insertionRowDifference
      (fun k : LowerPos n => val0 ν (normalizeMongeTarget g k.row k.col)) e) =
      rowInsertionWeight (fun k : LowerPos n => ψ (val0 ν (g k.row k.col))) e := by
  rw [insertionRowDifference, dite_eq_left he, rowInsertionWeight, dite_eq_left he]
  let j : Fin n := ⟨e.col.val + 1, (Nat.succ_le_of_lt he).trans_lt e.row.isLt⟩
  have hj : j ≤ e.row := Nat.succ_le_of_lt he
  change ψ (val0 ν (normalizeMongeTarget g e.row e.col) -
      val0 ν (normalizeMongeTarget g e.row j)) =
    ψ (val0 ν (g e.row e.col)) - ψ (val0 ν (g e.row j)) -
      ψ (val0 ν (g e.col e.col)) + ψ (val0 ν (g j j))
  rw [val0_normalizeMongeTarget ν hnz _ _ e.col_le_row, val0_normalizeMongeTarget ν hnz _ _ hj]
  simp only [map_sub]
  abel

/-- The full insertion values in word order are an independent family spanning the target values. -/
theorem fullInsertionBasisPositions_values {ω : LowerPos n → V} (hω : LinearIndependent ℚ ω) :
    let p := (fullInsertionBasisPositions n).map (rowInsertionWeight ω)
    LinearIndependent ℚ p.get ∧
      Submodule.span ℚ (Set.range ω) = Submodule.span ℚ (Set.range p.get) := by
  intro p
  let e : Fin p.length ≃ LowerPos n :=
    (finCongr (List.length_map (f := rowInsertionWeight ω))).trans (fullInsertionBasisEquiv n)
  have he : p.get = rowInsertionWeight ω ∘ e := by
    funext i
    change ((fullInsertionBasisPositions n).map (rowInsertionWeight ω))[i.val] = _
    rw [List.getElem_map]
    rfl
  obtain ⟨hli, hspan⟩ := rowInsertionWeight_basis hω
  rw [he]
  refine ⟨hli.comp e e.injective, ?_⟩
  rw [Set.range_comp, Set.range_eq_univ.mpr e.surjective, Set.image_univ]
  exact hspan

variable {m : ℕ}

/-- A lower Monge target gives opposite triangular factors and a tensor on a full basis
of its values. -/
structure MongeTargetLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) where
  /-- The invertible target. -/
  target : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- The upper factor on the left of the reversing permutation. -/
  left : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- The diagonal to the right of the reversing permutation. -/
  diagonal : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- The right upper unitriangular factor. -/
  right : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ
  /-- The translation between the lower lift and the product of the upper factors. -/
  tensor : V ⊗[ℚ] V
  /-- The basis of normalized differences and original diagonal values. -/
  basisValues : List V
  /-- The matrix represented by the target unit. -/
  target_eq : target.val = g
  /-- The left factor is upper unitriangular. -/
  leftUni : IsUpperUni left.val
  /-- The diagonal has nonzero entries. -/
  diagUnit : IsDiagUnit diagonal.val
  /-- The right factor is upper unitriangular. -/
  rightUni : IsUpperUni right.val
  /-- The opposite triangular factorization of the target. -/
  matrix_eq : target = left * permMatrixUnit K (m + 1) Fin.revPerm * diagonal * right
  /-- The lower lift differs from the lifts of the displayed factors by its tensor. -/
  lift_eq : rowLowerLift ν ψ target =
    rowTensorTranslation tensor *
      (rowUpperLift ν ψ left * rowPermutationLift ν ψ m Fin.revPerm *
        rowUpperLift ν ψ diagonal * rowUpperLift ν ψ right)
  /-- Adding the target diagonal self-pairing gives the full triangular tensor. -/
  tensorTri : ChartTriangularTensor basisValues (tensor + rowDiagTensor ν ψ g g)
  /-- The basis values are independent. -/
  valuesIndependent : LinearIndependent ℚ basisValues.get
  /-- The basis spans precisely the target value space. -/
  values_span : Submodule.span ℚ (Set.range fun e : LowerPos (m + 1) =>
      ψ (val0 ν (g e.row e.col))) = Submodule.span ℚ (Set.range basisValues.get)

/-- Normalize a Monge target, build its full reversing chart, and retain the insertion basis. -/
theorem exists_mongeTargetLift_basis (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hgl : ∀ i j, i < j → g i j = 0)
    (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    ∃ A : MongeTargetLift ν ψ g,
      A.basisValues = (fullInsertionBasisPositions (m + 1)).map
        (rowInsertionWeight (fun e => ψ (val0 ν (g e.row e.col)))) := by
  let w := insertionWord (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
  let s := List.replicate w.length DeodharStep.stay
  let ω (e : LowerPos (m + 1)) := ψ (val0 ν (g e.row e.col))
  have hgD (j : Fin (m + 1)) : g j j ≠ 0 := hgz j j le_rfl
  let D := upperDiagonalUnit (fun j => g j j) hgD
  have hD : IsDiagUnit D.val := by
    refine ⟨fun i j h => diagonal_apply_ne _ h, fun j => ?_⟩
    change IsUnit (diagonal (fun j => g j j) j j)
    rw [diagonal_apply_eq]
    exact isUnit_iff_ne_zero.mpr (hgD j)
  have hn := normalizeMongeTarget_unitri hgl hgD
  obtain ⟨q, hLen, hqz, hProd, hVal⟩ := exists_fullInsertion ν hn
    (normalizeMongeTarget_ne_zero hgz) (normalizeMongeTarget_monge ν hgz hm)
  let f := fun i => q.getD i 0
  let L := deodharProdUnit (m := m) w s f
  have hLen' : q.length = w.length := hLen
  have hL : L.val = normalizeMongeTarget g := by
    change (deodharProdUnit (m := m) w s f).val = _
    rw [deodharProdUnit_val, deodharProd_all_stay hLen'.symm]
    exact hProd
  have hP : deodharPerm (n := m + 1) w s = 1 := all_stay_perm w
  have hB : deodharLowerUnit (m := m) 1 w s f = L := by
    unfold deodharLowerUnit
    rw [hP, mul_one, map_one, inv_one, mul_one, one_mul]
  have hLift : rowDeodharLift ν ψ w s f = rowLowerLift ν ψ L := by
    rw [rowDeodharLift_lower_one ν ψ (all_stay_valid w) f, hB, hP, map_one, mul_one]
  have hred : (permutationCoxeterSystem (m + 1)).IsReduced w := isReduced_insertionWord _
  have hqStay : DeodharStayNonzero s f := by
    have he := deodharStayNonzero_all_stay q hqz
    rw [hLen'] at he
    exact he
  have hsLen : s.length = w.length := by simp [s]
  obtain ⟨F⟩ := chartUpperForm_reduced ν ψ hred hsLen hqStay
  have hWord : wordPerm (n := m + 1) w = Fin.revPerm := wordPerm_insertionWord _
  have hForm : Nonempty (ChartUpperForm ν ψ Fin.revPerm (chartOmissionValues ν ψ s f)
      L (rowLowerLift ν ψ L)) := by
    rw [← hLift, ← hWord]
    exact ⟨F⟩
  obtain ⟨F'⟩ := hForm
  obtain ⟨Λ, N, η, hΛ, hN, hM, hA, hTri⟩ := F'.appendDiagonal hD
  let p := chartOmissionValues ν ψ s f ++ List.ofFn (fun j => ψ (val0 ν (D.val j j)))
  have hpO : chartOmissionValues ν ψ s f =
      (fullInsertionPositions (m + 1)).map (rowInsertionWeight ω) := by
    have he : omissionCoeffs s f = q := by
      change omissionCoeffs (List.replicate w.length .stay) (fun i => q.getD i 0) = q
      rw [← hLen', omissionCoeffs_all_stay]
    rw [chartOmissionValues, he]
    calc
      _ = (q.map (val0 ν)).map ψ := by simp [List.map_map]
      _ = _ := by
        rw [hVal, List.map_map]
        exact List.map_congr_left fun e h =>
          insertionWeight_normalized_difference ν ψ hgz (mem_fullInsertionPositions.mp h)
  have hpD : List.ofFn (fun j => ψ (val0 ν (D.val j j))) =
      (List.ofFn insertionDiagPos).map (rowInsertionWeight ω) := by
    rw [List.map_ofFn]
    congr 1
    funext j
    change ψ (val0 ν (diagonal (fun a => g a a) j j)) =
      rowInsertionWeight ω (LowerPos.mk j j le_rfl)
    simp only [diagonal_apply_eq, rowInsertionWeight_diag, ω, LowerPos.row_mk, LowerPos.col_mk]
  have hp : p = (fullInsertionBasisPositions (m + 1)).map (rowInsertionWeight ω) := by
    simp only [p, hpO, hpD, fullInsertionBasisPositions, List.map_append]
  have hBasis : LinearIndependent ℚ p.get ∧
      Submodule.span ℚ (Set.range ω) = Submodule.span ℚ (Set.range p.get) := by
    rw [hp]
    exact fullInsertionBasisPositions_values hi
  have hd (j : Fin (m + 1)) : D.val j j = g j j := diagonal_apply_eq _ _
  have hSelf : rowDiagTensor ν ψ D.val D.val = rowDiagTensor ν ψ g g := by
    simp only [rowDiagTensor, hd]
  have hL' : IsLowerUni L.val := hL.symm ▸ hn
  refine ⟨⟨L * D, F'.left, Λ, N, η, p, ?_, F'.leftUni, hΛ, hN, hM, ?_, ?_,
    hBasis.1, hBasis.2⟩, hp⟩
  · rw [Units.val_mul, hL]
    exact normalizeMongeTarget_mul_diag hgD
  · rw [rowLowerLift_mul_diag ν ψ hL' hD]
    exact hA
  · rw [← hSelf]
    exact hTri

/-- Normalize a Monge target, build its full reversing chart, and reattach its diagonal. -/
theorem exists_mongeTargetLift (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hgl : ∀ i j, i < j → g i j = 0)
    (hgz : ∀ i j, j ≤ i → g i j ≠ 0)
    (hm : IsStrictMongeValue (fun e : LowerPos (m + 1) => val0 ν (g e.row e.col)))
    (hi : LinearIndependent ℚ (fun e : LowerPos (m + 1) => ψ (val0 ν (g e.row e.col)))) :
    Nonempty (MongeTargetLift ν ψ g) := by
  obtain ⟨A, _⟩ := exists_mongeTargetLift_basis ν ψ hgl hgz hm hi
  exact ⟨A⟩

end Counting
