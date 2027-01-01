module

public import SchubertCounting.Paper.CountingTriangleLatticeMatrix
public import SchubertCounting.Paper.CountingSpanClearStep
public import SchubertCounting.Paper.CountingChartsInverseRead
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Top-to-bottom Gaussian pivots over a division ring -/

@[expose] public section

namespace Counting

open Matrix
open scoped BigOperators

variable {n : ℕ} {D : Type*} [DivisionRing D]

/-- The left span of the rows before the given position. -/
def gaussianRowSpan (A : Matrix (Fin n) (Fin n) D) (k : ℕ) : Submodule D (Fin n → D) :=
  Submodule.span D (A.row '' {i | i.val < k})

/-- The row after clearing the first k pivot columns. -/
noncomputable def gaussianClearRow (A : Matrix (Fin n) (Fin n) D) (k : ℕ)
    (i : Fin n) : Fin n → D :=
  clearRow (gaussianRowSpan A k) (A.row i)

private theorem gaussianRowSpan_succ (A : Matrix (Fin n) (Fin n) D) (i : Fin n) :
    gaussianRowSpan A (i.val + 1) = gaussianRowSpan A i.val ⊔ Submodule.span D {A.row i} := by
  unfold gaussianRowSpan
  rw [← Submodule.span_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
    · exact .inl ⟨j, h, rfl⟩
    · exact .inr (congrArg A.row (Fin.ext h))
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, hj.trans (Nat.lt_succ_self _), rfl⟩
    · exact ⟨i, Nat.lt_succ_self _, rfl⟩

/-- For an invertible matrix, each row stays nonzero after clearing it against the span of the
earlier rows. -/
theorem gaussianClearRow_ne_zero {A : Matrix (Fin n) (Fin n) D}
    (hA : IsUnit A) (i : Fin n) : gaussianClearRow A i.val i ≠ 0 := by
  intro h
  change clearRow (gaussianRowSpan A i.val) (A.row i) = 0 at h
  exact ((Matrix.linearIndependent_rows_of_isUnit hA).linearIndepOn _).notMem_span_of_insert
    (lt_irrefl i.val) (clearRow_eq_zero_iff.mp h)

/-- The first nonzero column of the row encountered at its Gaussian elimination step. -/
noncomputable def gaussianPivotColumn (A : Matrix (Fin n) (Fin n) D)
    (hA : IsUnit A) (i : Fin n) : Fin n :=
  rowLead (gaussianClearRow A i.val i) (gaussianClearRow_ne_zero hA i)

/-- The cleared row begins at the pivot column. -/
theorem gaussianPivotColumn_begins (A : Matrix (Fin n) (Fin n) D) (hA : IsUnit A)
    (i : Fin n) : RowBegins (gaussianClearRow A i.val i) (gaussianPivotColumn A hA i) :=
  rowBegins_lead (gaussianClearRow_ne_zero hA i)

/-- Clearing one more row is the Gaussian subtraction by the pivot on that row.
The multiplier acts on the left over an arbitrary division ring. -/
theorem gaussianClearRow_step (A : Matrix (Fin n) (Fin n) D) (hA : IsUnit A)
    (k i : Fin n) :
    let p := gaussianPivotColumn A hA k
    gaussianClearRow A (k.val + 1) i =
      gaussianClearRow A k.val i -
        (gaussianClearRow A k.val i p * (gaussianClearRow A k.val k p)⁻¹) •
          gaussianClearRow A k.val k := by
  intro p
  unfold gaussianClearRow
  rw [gaussianRowSpan_succ]
  exact clearRow_sup_span (gaussianPivotColumn_begins A hA k) (A.row i)

private theorem gaussianPivotColumn_injective (A : Matrix (Fin n) (Fin n) D)
    (hA : IsUnit A) : Function.Injective (gaussianPivotColumn A hA) := by
  have hEarlier {i j : Fin n} (hij : i < j) :
      gaussianPivotColumn A hA i ≠ gaussianPivotColumn A hA j := by
    intro he
    let W := gaussianRowSpan A j.val
    have hRow : A.row i ∈ W := Submodule.subset_span ⟨i, hij, rfl⟩
    have hSub : gaussianRowSpan A i.val ≤ W :=
      Submodule.span_mono fun _ ⟨k, hk, heq⟩ => ⟨k, hk.trans hij, heq⟩
    have hDif := hSub (clearRow_spec (gaussianRowSpan A i.val) (A.row i)).1
    have hClr : gaussianClearRow A i.val i ∈ W := by
      change clearRow (gaussianRowSpan A i.val) (A.row i) ∈ W
      simpa only [sub_sub_cancel] using W.sub_mem hRow hDif
    have hPivot : ColumnPivot W (gaussianPivotColumn A hA i) :=
      ⟨_, hClr, gaussianPivotColumn_begins A hA i⟩
    have hZero := (clearRow_spec W (A.row j)).2 _ hPivot
    rw [he] at hZero
    exact (gaussianPivotColumn_begins A hA j).1 hZero
  intro i j h
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (hEarlier hlt h).elim
  · exact he
  · exact (hEarlier hgt h.symm).elim

variable {m : ℕ}

local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) D)ˣ

/-- The cleared rows, permuted by their pivot columns, supply the upper tail of a
Bruhat factorization over any division ring. -/
theorem exists_lowerBruhatForm_gaussian (A : U) :
    ∃ F : LowerBruhatForm A, ∀ j,
      gaussianPivotColumn A.val A.isUnit (F.perm j) = j ∧
        gaussianClearRow A.val (F.perm j).val (F.perm j) j = F.upper.val j j := by
  classical
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) D := fun i => gaussianClearRow A.val i.val i
  have hCoe (i : Fin (m + 1)) :
      ∃ c : Fin (m + 1) → D, (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val),
        c j • A.val.row j) = A.val.row i - R.row i := by
    let s := Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val)
    have h : A.val.row i - R.row i ∈ Submodule.span D (A.val.row '' (↑s : Set (Fin (m + 1)))) := by
      simpa [gaussianRowSpan, R, Matrix.row, gaussianClearRow, s] using
        (clearRow_spec (gaussianRowSpan A.val i.val) (A.val.row i)).1
    rw [Submodule.mem_span_image_finset_iff_exists_fun'] at h
    exact h
  choose c hc using hCoe
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) D := fun i j => if j.val < i.val then c i j else 0
  have hT (i : Fin (m + 1)) : (T * A.val).row i = A.val.row i - R.row i := by
    rw [Matrix.row_mul_eq_vecMul_row, Matrix.vecMul_eq_sum, ← hc i, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    change (if j.val < i.val then c i j else 0) • A.val.row j =
      if j.val < i.val then c i j • A.val.row j else 0
    by_cases h : j.val < i.val <;> simp [h]
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) D := 1 - T
  have hC : IsLowerUni C := by
    constructor
    · intro i j hij
      change (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i
        j - (if j.val < i.val then c i j else 0) = 0
      have hn : ¬ j.val < i.val := not_lt_of_ge (show i.val ≤ j.val from hij.le)
      rw [Matrix.one_apply_ne hij.ne, ite_eq_right hn, sub_zero]
    · intro i
      change (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) D) i
        i - (if i.val < i.val then c i i else 0) = 1
      rw [Matrix.one_apply_eq, ite_eq_right (lt_irrefl i.val), sub_zero]
  have hCR : C * A.val = R := by
    rw [show C = 1 - T from rfl, sub_mul, Matrix.one_mul]
    ext i j
    have h := congrFun (hT i) j
    change (T * A.val) i j = A.val i j - R i j at h
    change A.val i j - (T * A.val) i j = R i j
    rw [h, sub_sub_cancel]
  obtain ⟨Y, hY, hYC, hCY⟩ := hC.exists_lowerUni_inv
  let L : U := ⟨Y, C, hYC, hCY⟩
  let p := gaussianPivotColumn A.val A.isUnit
  have hpInj := gaussianPivotColumn_injective A.val A.isUnit
  let e := Equiv.ofBijective p ⟨hpInj, Finite.surjective_of_injective hpInj⟩
  let ρ := e.symm
  have hp (j : Fin (m + 1)) : gaussianPivotColumn A.val A.isUnit (ρ j) = j :=
    e.apply_symm_apply j
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) D := R.submatrix ρ id
  have hB : InUpperBorel B := by
    have hLead (j) : RowBegins (B.row j) j := by
      change RowBegins (gaussianClearRow A.val (ρ j).val (ρ j)) j
      simpa only [hp j] using gaussianPivotColumn_begins A.val A.isUnit (ρ j)
    exact ⟨fun i j h => (hLead i).2 j h, fun j => isUnit_iff_ne_zero.mpr (hLead j).1⟩
  obtain ⟨Bi, _, hBiB, hBBi⟩ := hB.exists_inv
  let tail : U := ⟨B, Bi, hBBi, hBiB⟩
  have hPR : permBlock ρ * B = R := by
    ext i j
    rw [permBlock_mul_apply]
    change R (ρ (ρ.symm i)) j = R i j
    rw [Equiv.apply_symm_apply]
  have hFactor : A = L * permMatrixUnit D (m + 1) ρ * tail := by
    apply Units.ext
    change A.val = Y * permBlock ρ * B
    rw [Matrix.mul_assoc, hPR, ← hCR, ← Matrix.mul_assoc, hYC, Matrix.one_mul]
  exact ⟨⟨L, ρ, tail, hY, hB, hFactor⟩, fun j => ⟨hp j, rfl⟩⟩

/-- The pivot in column j of top-to-bottom Gaussian elimination is the upper
tail's diagonal entry, and occurs at the row specified by the Bruhat permutation. -/
theorem LowerBruhatForm.gaussian_pivots {A : U} (F : LowerBruhatForm A) (j : Fin (m + 1)) :
    gaussianPivotColumn A.val A.isUnit (F.perm j) = j ∧
      gaussianClearRow A.val (F.perm j).val (F.perm j) j = F.upper.val j j := by
  obtain ⟨G, hG⟩ := exists_lowerBruhatForm_gaussian A
  rw [F.perm_eq G, F.diagonal_eq G j]
  exact hG j

variable {Γ V : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup V]

/-- Pivot values in a prescribed row order, read at the original row labels. -/
noncomputable def divisionRingOrderedPivotValues (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (π : Equiv.Perm (Fin (m + 1))) : Fin (m + 1) → V := fun i =>
  let B := (permMatrixUnit D (m + 1) π)⁻¹ * A
  let j := π.symm i
  ψ (val0 ν (gaussianClearRow B.val j.val j (gaussianPivotColumn B.val B.isUnit j)))

/-- The Gaussian reading agrees with the pivot values of every lower Bruhat
factorization after reordering the rows. -/
theorem divisionRingOrderedPivotValues_eq (ν : AddValuation D (WithTop Γ)) (ψ : Γ →+ V)
    (A : U) (π : Equiv.Perm (Fin (m + 1)))
    (F : LowerBruhatForm ((permMatrixUnit D (m + 1) π)⁻¹ * A)) :
    divisionRingOrderedPivotValues ν ψ A π = F.pivotValues ν ψ ∘ π.symm := by
  funext i
  let j := F.perm.symm (π.symm i)
  have h := F.gaussian_pivots j
  rw [show F.perm j = π.symm i from F.perm.apply_symm_apply _] at h
  simp only [divisionRingOrderedPivotValues, Function.comp_apply, LowerBruhatForm.pivotValues]
  rw [h.1, h.2]

end Counting
