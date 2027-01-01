module

public import SchubertCounting.FlagVarieties.Foundations.TypeA.MatrixBruhatDecomposition
public import SchubertCounting.Paper.CountingGenericDeodharCover
public import SchubertCounting.Paper.CountingSpanChartWord
public import SchubertCounting.Paper.CountingTriangleLatticeFrames

/-! # Intrinsic pivot values of a matrix -/

@[expose] public section

namespace Counting

open Matrix

variable {m : ℕ} {K : Type*}

namespace LowerBruhatForm

variable [DivisionRing K] {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ}

/-- The pivot permutation is independent of the chosen lower Bruhat factors. -/
theorem perm_eq (F G : LowerBruhatForm (m := m) (K := K) A) : F.perm = G.perm :=
  perm_eq_of_lowerUni F.lowerUni G.lowerUni F.upperBorel G.upperBorel
    (congrArg Units.val (F.factor_eq.symm.trans G.factor_eq))

private theorem lower_mul_diag {D E : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hD : ∀ i j, i < j → D i j = 0) (hE : ∀ i j, i < j → E i j = 0) (i) :
    (D * E) i i = D i i * E i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hE _ _ h, mul_zero]
    · rw [hD _ _ h, zero_mul]
  · simp

/-- The upper tail's diagonal entries are independent of the lower Bruhat factorization. -/
theorem diagonal_eq (F G : LowerBruhatForm (m := m) (K := K) A) (j : Fin (m + 1)) :
    F.upper.val j j = G.upper.val j j := by
  obtain ⟨Y, hY, hYG⟩ := G.lowerUni.exists_lower_inv
  have hYd (i) : Y i i = 1 := by
    have h := congrFun (congrFun hYG i) i
    rw [lower_mul_diag hY G.lowerUni.1, G.lowerUni.2 i, mul_one, Matrix.one_apply_eq] at h
    exact h
  have hA := congrArg Units.val (F.factor_eq.symm.trans G.factor_eq)
  change F.lower.val * permBlock F.perm * F.upper.val =
    G.lower.val * permBlock G.perm * G.upper.val at hA
  rw [← F.perm_eq G] at hA
  let C := G.upper * F.upper⁻¹
  have hC : InUpperBorel C.val := G.upperBorel.mul F.upperBorel.unit_inv_mem
  have h2 : Y * F.lower.val * permBlock F.perm = permBlock F.perm * C.val := calc
    _ = Y * (F.lower.val * permBlock F.perm * F.upper.val) * F.upper.inv := by
      simp only [Matrix.mul_assoc]
      rw [show F.upper.val * F.upper.inv = 1 from F.upper.val_inv, Matrix.mul_one]
    _ = Y * G.lower.val * permBlock F.perm * C.val := by
      rw [hA]
      simp only [C, Units.val_mul, Matrix.mul_assoc]
      rfl
    _ = _ := by rw [hYG, Matrix.one_mul]
  have hdiag := congrFun (congrFun h2 (F.perm j)) j
  rw [mul_permBlock_apply, permBlock_mul_apply, Equiv.symm_apply_apply,
    lower_mul_diag hY F.lowerUni.1, hYd, F.lowerUni.2, mul_one] at hdiag
  have he : C * F.upper = G.upper := by simp [C, mul_assoc]
  calc
    _ = (C * F.upper).val j j := by
      change F.upper.val j j = (C.val * F.upper.val) j j
      rw [IsUpper.mul_apply_self hC.1 F.upperBorel.1, ← hdiag, one_mul]
    _ = _ := by rw [he]

variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V]

/-- The pivot values defined from any two lower Bruhat forms agree. -/
theorem pivotValues_eq (F G : LowerBruhatForm (m := m) (K := K) A)
    (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V) :
    F.pivotValues ν ψ = G.pivotValues ν ψ := by
  funext j
  unfold pivotValues
  rw [← F.perm_eq G, F.diagonal_eq G]

end LowerBruhatForm

section Field

variable [Field K]

private theorem upperBorel_of_isUnit {b : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (ht : b.IsUpperTriangular) (hu : IsUnit b) : InUpperBorel b := by
  have hd : b.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det b).mp hu).ne_zero
  rw [Matrix.det_of_isUpperTriangular ht] at hd
  exact ⟨fun _ _ h => ht h, fun i =>
    isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i))⟩

/-- An invertible matrix admits a lower Bruhat form, by applying the distinguished chart
construction to an upper Bruhat factorization. -/
theorem exists_lowerBruhatForm (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    Nonempty (LowerBruhatForm (m := m) (K := K) A) := by
  obtain ⟨B, C, w, hB, hC, hBu, hCu, hA⟩ :=
    FlagVarieties.Foundations.TypeA.exists_upper_perm_upper_of_isUnit A.val A.isUnit
  have hpiv : (FlagVarieties.Foundations.pivotMatrix (K := K) w) = permBlock w := by
    ext i j
    simp [FlagVarieties.Foundations.pivotMatrix, permBlock_apply, eq_comm]
  rw [hpiv] at hA
  let word := insertionWord w
  obtain ⟨steps, q, b, _, hv, _, hb, hprod⟩ :=
    exists_deodharProd word 1 (upperBorel_of_isUnit hB hBu)
  have hw : wordPerm word = w := wordPerm_insertionWord w
  rw [hw] at hprod
  let L := deodharLowerUnit (m := m) 1 word steps q
  let ρ := deodharPerm word steps
  have hl : IsLowerUni L.val := by
    rw [deodharLowerUnit_val]
    exact isLowerUni_deodharLower hv q
  have htail := hb.mul (upperBorel_of_isUnit hC hCu)
  obtain ⟨D, _, hD₁, hD₂⟩ := htail.exists_inv
  let R : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ := ⟨b * C, D, hD₂, hD₁⟩
  have he := permBlock_mul_deodharProd (Q := K) 1 word steps q
  rw [permBlock_one, Matrix.one_mul, one_mul] at he
  refine ⟨⟨L, ρ, R, hl, htail, Units.ext ?_⟩⟩
  change A.val = L.val * permBlock ρ * (b * C)
  rw [hA, hprod, Matrix.mul_assoc, he, deodharLowerUnit_val]

variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V]

/-- Pivot values of an invertible matrix, defined using any lower Bruhat form. -/
noncomputable def matrixPivotValues (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    (A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ) :
    Fin (m + 1) → V := (Classical.choice (exists_lowerBruhatForm A)).pivotValues ν ψ

/-- The matrix pivot values are the pivot values of any lower Bruhat form. -/
theorem matrixPivotValues_eq (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (F : LowerBruhatForm (m := m) (K := K) A) :
    matrixPivotValues ν ψ A = F.pivotValues ν ψ :=
  (Classical.choice (exists_lowerBruhatForm A)).pivotValues_eq F ν ψ

/-- Multiplication on the right by an upper unitriangular factor preserves the pivot values. -/
theorem matrixPivotValues_mul_upperUni (ν : AddValuation K (WithTop Γ)) (ψ : Γ →+ V)
    {A R : (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ} (hR : IsUpperUni R.val) :
    matrixPivotValues ν ψ (A * R) = matrixPivotValues ν ψ A := by
  let F := Classical.choice (exists_lowerBruhatForm A)
  let G : LowerBruhatForm (A * R) :=
    ⟨F.lower, F.perm, F.upper * R, F.lowerUni, F.upperBorel.mul hR.inUpperBorel,
      by simpa only [mul_assoc] using congrArg (· * R) F.factor_eq⟩
  rw [matrixPivotValues_eq ν ψ G, matrixPivotValues_eq ν ψ F]
  funext j
  simp only [G, LowerBruhatForm.pivotValues, Units.val_mul,
    IsUpper.mul_apply_self F.upperBorel.1 hR.1, hR.2, mul_one]

end Field
end Counting
