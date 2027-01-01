module

public import SchubertCounting.Paper.CountingIncidenceRowCoordinates
public import SchubertCounting.Paper.CountingGenericCharts
public import SchubertCounting.Paper.CountingFormsBasic
public import SchubertCounting.Paper.CountingGaussTransferChart
public import SchubertCounting.FlagVarieties.Charts.BigCellPoints

/-! # The incidence equations in flag coordinates over a ring -/

@[expose] public section

namespace Counting.Incidence

open Matrix FlagVarieties BruhatIntervals.TypeA

noncomputable section

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The lower triangular positions excluded from the stabilizer of the permuted flag. -/
abbrev IncidenceExcludedPos (z : Equiv.Perm (Fin n)) :=
  {e : LowerPos n // ¬ z.symm e.row ≤ z.symm e.col}

/-- The relative frame before conjugating by the common permutation. -/
def chartIncidenceConjugate (a a' z : Equiv.Perm (Fin n)) (T : Matrix (Fin n) (Fin n) R)
    (q : Fin (numParams a a' z) → R) : Matrix (Fin n) (Fin n) R :=
  shearXInv a z (xPart (paramCount a z) q) * T * shearX a' z (yPart (paramCount a z) q)

/-- An inverse for the chart frame over every coefficient ring. -/
theorem chartMatrix_mul_explicit_inverse {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (q : ℕ → R) :
    chartMatrix a z q * (permBlock z.symm * shearXInv a z q) = 1 := by
  rw [chartMatrix_eq hz]
  calc
    _ = shearX a z q * (permBlock z * permBlock z.symm) * shearXInv a z q := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [permBlock_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, permBlock_one, Matrix.mul_one,
        shearX_mul_shearXInv]

/-- A Deodhar chart frame defines a flag over any commutative ring. -/
theorem chartMatrix_det_isUnit {a z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a) (q : ℕ → R) :
    IsUnit (chartMatrix a z q).det :=
  Matrix.isUnit_det_of_right_inverse (chartMatrix_mul_explicit_inverse hz q)

private theorem conjugate_chart_incidence_lower {a a' z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) R} (hT : IsLowerTri T) (q : Fin (numParams a a' z) → R) :
    IsLowerTri (chartIncidenceConjugate a a' z T q) :=
  lower_mul (lower_mul (isLowerUni_shearXInv hz _).1 hT) (isLowerUni_shearX hz' _).1

/-- The forbidden entries cut out equality of the two chart flags over every
commutative algebra, including when the algebra has nilpotents. -/
theorem chartIncidence_forbidden_iff_flags {a a' z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) R} (hT : IsLowerTri T) (hU : IsUnit T.det)
    (q : Fin (numParams a a' z) → R) :
    let x := xPart (paramCount a z) q
    let y := yPart (paramCount a z) q
    (∀ e : IncidenceExcludedPos z, chartIncidenceConjugate a a' z T q e.val.row e.val.col = 0) ↔
      matrixFlag (chartMatrix a z x) (chartMatrix_det_isUnit hz x) =
        matrixFlag (T * chartMatrix a' z y)
            (by rw [Matrix.det_mul]; exact hU.mul (chartMatrix_det_isUnit hz' y)) := by
  dsimp only
  let S := chartIncidenceConjugate a a' z T q
  have hS : IsLowerTri S := conjugate_chart_incidence_lower hz hz' hT q
  have hComp :
      (chartMatrix a z (xPart (paramCount a z) q))⁻¹ *
          (T * chartMatrix a' z (yPart (paramCount a z) q)) =
        permBlock z.symm * S * permBlock z := by
    rw [Matrix.inv_eq_right_inv (chartMatrix_mul_explicit_inverse hz _), chartMatrix_eq hz']
    simp only [S, chartIncidenceConjugate, Matrix.mul_assoc]
  rw [matrixFlag_eq_iff, hComp]
  constructor
  · intro h i j hij
    rw [permBlock_mul_mul_permBlock_apply, Equiv.symm_symm]
    have hj : j < i := hij
    by_cases hji : z j ≤ z i
    · have hbad : ¬ z.symm (z i) ≤ z.symm (z j) := by
        simpa only [Equiv.symm_apply_apply] using hj.not_ge
      exact h ⟨LowerPos.mk (z i) (z j) hji, hbad⟩
    · exact hS (z i) (z j) (not_le.mp hji)
  · intro h e
    have hi := h (i := z.symm e.val.row) (j := z.symm e.val.col) (not_le.mp e.property)
    rw [permBlock_mul_mul_permBlock_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at hi
    exact hi

private theorem spaceElem_entry_of_allowed (z : Equiv.Perm (Fin n)) (s : AllowedPos z → R)
    (e : AllowedPos z) : spaceElem s e.val.row e.val.col = s e := by
  rw [spaceElem, Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    rw [ite_eq_right_iff]
    exact fun h => (hf (Subtype.ext (LowerPos.ext h.1 h.2))).elim
  · simp

private theorem eq_spaceElem_of_forbidden_zero (z : Equiv.Perm (Fin n))
    (S : Matrix (Fin n) (Fin n) R) (hS : IsLowerTri S)
    (h : ∀ e : IncidenceExcludedPos z, S e.val.row e.val.col = 0) :
    S = spaceElem fun f : AllowedPos z => S f.val.row f.val.col := by
  let s (f : AllowedPos z) := S f.val.row f.val.col
  refine Matrix.ext fun i j => ?_
  change S i j = spaceElem s i j
  rcases lt_or_ge i j with hij | hji
  · rw [hS i j hij, ← supportedMatrix_eq_spaceElem]
    exact (supportedMatrix_lower s hij).symm
  · by_cases hz : z.symm i ≤ z.symm j
    · exact (spaceElem_entry_of_allowed z s ⟨LowerPos.mk i j hji, hz⟩).symm
    · rw [show S i j = 0 from h ⟨LowerPos.mk i j hji, hz⟩, spaceElem]
      symm
      apply Finset.sum_eq_zero
      intro f _
      rw [ite_eq_right_iff]
      intro hf
      exact (hz (hf.1 ▸ hf.2 ▸ f.property)).elim

/-- The forbidden entries are precisely the equations of the incidence image.
The support minor also gives a unique supported source over any coefficient algebra. -/
theorem chartIncidence_forbidden_iff_image {a a' z : Equiv.Perm (Fin n)}
    (hz : (permutationCoxeterSystem n).BruhatLE z a)
    (hz' : (permutationCoxeterSystem n).BruhatLE z a')
    {T : Matrix (Fin n) (Fin n) R} (hT : IsLowerTri T) (q : Fin (numParams a a' z) → R) :
    (∀ e : IncidenceExcludedPos z, chartIncidenceConjugate a a' z T q e.val.row e.val.col = 0) ↔
      ∃! s : AllowedPos z → R,
          (fun e : LowerPos n => T e.row e.col) = paramMatrix a a' z q *ᵥ s := by
  let x := xPart (paramCount a z) q
  let y := yPart (paramCount a z) q
  let X := shearX a z x
  let Xi := shearXInv a z x
  let Y := shearX a' z y
  let Yi := shearXInv a' z y
  let M := paramMatrix a a' z q
  let B : Matrix (AllowedPos z) (AllowedPos z) R := M.submatrix Subtype.val id
  let S := chartIncidenceConjugate a a' z T q
  have hX := isLowerUni_shearX hz x
  have hYi := isLowerUni_shearXInv hz' y
  have hXiX : Xi * X = 1 := shearXInv_mul_shearX _ _ _
  have hXXi : X * Xi = 1 := shearX_mul_shearXInv _ _ _
  have hYiY : Yi * Y = 1 := shearXInv_mul_shearX _ _ _
  have hYYi : Y * Yi = 1 := shearX_mul_shearXInv _ _ _
  have hB : IsUnit B.det := by
    change IsUnit (supportSquare (z := z) X Yi).det
    rw [det_supportSquare hX hYi]
    exact isUnit_one
  constructor
  · intro h
    let s (f : AllowedPos z) := S f.val.row f.val.col
    have hS : S = spaceElem s :=
      eq_spaceElem_of_forbidden_zero z S (conjugate_chart_incidence_lower hz hz' hT q) h
    have hT' : T = X * spaceElem s * Yi := by
      rw [← hS]
      change T = X * (Xi * T * Y) * Yi
      rw [show X * (Xi * T * Y) * Yi = (X * Xi) * T * (Y * Yi) by simp only [Matrix.mul_assoc],
        hXXi, hYYi, Matrix.one_mul, Matrix.mul_one]
    have hs : (fun e : LowerPos n => T e.row e.col) = M *ᵥ s :=
      funext fun e => (congrFun (congrFun hT' e.row) e.col).trans (mul_spaceElem_mul_eq X Yi s e)
    refine ⟨s, hs, fun t ht => ?_⟩
    have hb : B *ᵥ t = B *ᵥ s := funext fun f => congrFun (ht.symm.trans hs) f.val
    have hInv (v : AllowedPos z → R) : B⁻¹ *ᵥ (B *ᵥ v) = v := by
      rw [mulVec_mulVec, nonsing_inv_mul B hB, one_mulVec]
    exact (hInv t).symm.trans ((congrArg (fun v => B⁻¹ *ᵥ v) hb).trans (hInv s))
  · rintro ⟨s, hs, -⟩ e
    have hT' : T = X * spaceElem s * Yi := by
      refine Matrix.ext fun i j => ?_
      rcases lt_or_ge i j with hij | hji
      · rw [hT i j hij, ← supportedMatrix_eq_spaceElem]
        exact (sandwich_lower hX hYi s hij).symm
      · exact (congrFun hs (LowerPos.mk i j hji)).trans (mul_spaceElem_mul_eq X Yi s _).symm
    have hS : S = spaceElem s := by
      change Xi * T * Y = spaceElem s
      rw [hT', show Xi * (X * spaceElem s * Yi) * Y = (Xi * X) * spaceElem s * (Yi * Y) by
        simp only [Matrix.mul_assoc], hXiX, hYiY, Matrix.one_mul, Matrix.mul_one]
    change S e.val.row e.val.col = 0
    rw [hS, ← supportedMatrix_eq_spaceElem]
    have he : z.symm e.val.col < z.symm e.val.row := not_le.mp e.property
    have h := supportedMatrix_perm_upper s he
    simpa only [Equiv.apply_symm_apply] using h

end

end Counting.Incidence
