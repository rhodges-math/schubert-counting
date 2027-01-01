module

public import SchubertCounting.Paper.CountingFPOptWindowBasis
public import SchubertCounting.FPLinearAlgebra.FieldCode
public import SchubertCounting.LinearProgramming.Vectors.Search

/-!
# Selecting the first pivot in each window coordinate

In a reduced column basis ordered by row, the first selected row belonging to a coordinate
gives the echelon lift. The row is read by a bounded unary search.
-/

@[expose] public section

namespace Counting.OptFP

open Complexity FPLinearAlgebra LinearProgramming

/-- Index of the first pivot column in coordinate `i`, or `k` if there is none. -/
def windowFirstCol (rows : ℕ → ℕ) (l k i : ℕ) : ℕ :=
  firstIdx (fun j => rows j / (2 * l) = i) k

/-- The degree slot of the selected pivot row. -/
def windowFirstSlot (rows : ℕ → ℕ) (l k i : ℕ) : ℕ :=
  rows (windowFirstCol rows l k i) % (2 * l)

/-- Reading the first pivot column is polynomial-time in unary. -/
theorem windowFirstCol_unary {Rows : List Bool → ℕ → ℕ} {L K I : List Bool → ℕ}
    (hL : UnaryFn L) (hK : UnaryFn K) (hI : UnaryFn I)
    (hRows : UnaryFn fun w => Rows (pairFst w) (pairSnd w).length) :
    UnaryFn fun w => windowFirstCol (Rows w) (L w) (K w) (I w) := by
  apply UnaryFn.firstIdx_of_iff hK
    (FPPred.eq (hRows.div ((UnaryFn.const 2).mul hL.lift)) hI.lift)
  intro w j _
  simp

/-- The flattened row index recovers the coordinate and the degree slot. -/
theorem windowIndex_divMod {s l : ℕ} (p : Fin s × Fin (2 * l)) :
    (finProdFinEquiv p).val / (2 * l) = p.1.val ∧
      (finProdFinEquiv p).val % (2 * l) = p.2.val := by
  change (p.2.val + 2 * l * p.1.val) / (2 * l) = _ ∧
    (p.2.val + 2 * l * p.1.val) % (2 * l) = _
  rw [Nat.add_comm p.2.val, Nat.mul_comm (2 * l) p.1.val]
  exact FieldCode.div_mod_pos p.2.isLt

/-- The picked column has the first pivot in its coordinate, with the reported degree slot. -/
theorem windowFirstCol_spec {s l k : ℕ} (piv : Fin k → Fin s × Fin (2 * l))
    (hMono : StrictMono fun j => finProdFinEquiv (piv j)) (rows : ℕ → ℕ)
    (hRows : ∀ j : Fin k, rows j = (finProdFinEquiv (piv j)).val)
    (i : Fin s) (hi : ∃ j, (piv j).1 = i) :
    ∃ h : windowFirstCol rows l k i < k,
      let j : Fin k := ⟨windowFirstCol rows l k i, h⟩
      (piv j).1 = i ∧ (piv j).2.val = windowFirstSlot rows l k i ∧
      ∀ t < (piv j).2, (i, t) ∉ Set.range piv := by
  have hread (j : Fin k) : rows j / (2 * l) = (piv j).1.val := by
    rw [hRows, (windowIndex_divMod (piv j)).1]
  have hc : windowFirstCol rows l k i < k := by
    apply firstIdx_lt_iff.mpr
    obtain ⟨j, hj⟩ := hi
    exact ⟨j, j.isLt, (hread j).trans (congrArg Fin.val hj)⟩
  let j : Fin k := ⟨windowFirstCol rows l k i, hc⟩
  have hj : (piv j).1 = i := Fin.ext ((hread j).symm.trans (firstIdx_spec hc))
  refine ⟨hc, hj, ?_, ?_⟩
  · change (piv j).2.val = rows j % (2 * l)
    rw [hRows, (windowIndex_divMod (piv j)).2]
  · intro t ht
    rintro ⟨b, hb⟩
    have hb' : finProdFinEquiv (piv b) < finProdFinEquiv (piv j) := by
      apply windowIndex_lt.mpr
      rw [hb]
      exact Or.inr ⟨hj.symm, ht⟩
    have hbj : b < j := hMono.lt_iff_lt.mp hb'
    exact not_of_lt_firstIdx hbj ((hread b).trans (congrArg (fun p => p.1.val) hb))

end Counting.OptFP

