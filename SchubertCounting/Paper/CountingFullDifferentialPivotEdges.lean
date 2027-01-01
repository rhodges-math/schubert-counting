module

public import SchubertCounting.Paper.CountingFullDifferentialPivotRow
public import SchubertCounting.Paper.CountingFullDifferentialPivotCost

/-! # Support of the logarithmic pivot edges -/

@[expose] public section

namespace Counting

open FullDifferential Matrix

variable {ι V : Type*} [AddCommGroup V]

/-- The two increment equations give a logarithmic edge on the two affected pivots. -/
theorem PivotExchange.logPivotEdge {a b : ι → V} {ξ η : V} (e : PivotExchange a b ξ η) :
    LogPivotEdge a b := by
  refine .inr ⟨e.left, e.right, e.distinct, e.fixed, ?_⟩
  rw [e.left_eta, e.right_eta]
  abel

variable {m : ℕ} {k K : Type*} [CommRing k] [Field K] [Algebra k K] [Module K V] [Module k V]
local notation "U" => (Matrix (Fin (m + 1)) (Fin (m + 1)) K)ˣ

/-- An adjacent row exchange changes at most two intrinsic logarithmic pivots. -/
theorem LowerBruhatForm.log_row_pivotEdge {A : U} (F : LowerBruhatForm A)
    (D : Derivation k K V) (i : Fin m) :
    let s := adjSwap (n := m + 1) i
    LogPivotEdge (F.logPivots D) (matrixLogPivots D (permMatrixUnit K (m + 1) s * A) ∘ s) := by
  intro s
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  obtain ⟨hf, hp⟩ := F.log_row_exchange D i
  refine .inr ⟨l, r, letterLeft_ne_letterRight (n := m + 1) i, hf, ?_⟩
  have h := congrArg (fun p : V × V => p.1 + p.2) hp
  by_cases he : F.perm.symm l < F.perm.symm r
  · rw [ite_eq_left he] at h
    exact h.trans (logPivotReflect_sum D _ _)
  · rwa [ite_eq_right he] at h

/-- An adjacent column exchange also gives a logarithmic edge, by selection
or the two omission increments. -/
theorem matrix_log_column_edge (D : Derivation k K V) (A : U) (i : Fin m) :
    LogPivotEdge (matrixLogPivots D A)
      (matrixLogPivots D (A * permMatrixUnit K (m + 1) (adjSwap (n := m + 1) i))) := by
  obtain ⟨F⟩ := exists_lowerBruhatForm A
  rw [matrixLogPivots_eq D F]
  let l := letterLeft (n := m + 1) i
  let r := letterRight (n := m + 1) i
  by_cases h : F.perm r < F.perm l ∨ upperColumnRatio F.upper i = 0
  · obtain ⟨G, _, _, hG⟩ := F.log_column_select D i h
    rw [matrixLogPivots_eq D G]
    exact .inl hG.symm
  · have hlt : F.perm l < F.perm r := lt_of_le_of_ne
      (le_of_not_gt (fun hlt => h (.inl hlt))) (F.perm.injective.ne
        (letterLeft_ne_letterRight (n := m + 1) i))
    have hne : upperColumnRatio F.upper i ≠ 0 := fun e => h (.inr e)
    obtain ⟨G, _, _, _, e, _, _⟩ := F.log_column_omit D i hlt hne
    rw [matrixLogPivots_eq D G]
    exact e.logPivotEdge

end Counting
