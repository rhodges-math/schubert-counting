module

public import SchubertCounting.Paper.CountingFPOptWindowFinishRead
public import SchubertCounting.Paper.CountingFPOptWindowFirstLift

/-!
# Exact interior tests and return values

The reader for a normalized basis gives the interior test and, on success, the strict
lift of its first pivot in each coordinate. Its return code is the coefficient sum
of that lift, and the degree of the first pivot gives the diagonal order.
-/

@[expose] public section

namespace Counting.OptFP

open CanonFP FPLinearAlgebra Matrix SkewFields SkewFP FPNormRank

/-- A normalized window reader gives the pivot rows and canonical entries of its matrix. -/
structure WindowBasisSpec (F : FieldCode) (z : List Bool) (g d R : ℕ) {s l k : ℕ}
    (B : Matrix (Fin s × Fin (2 * l)) (Fin k) (SkewD (F.K z) g))
    (rows : Fin k → Fin s × Fin (2 * l)) (read : WindowBasisRead) : Prop where
  /-- The recorded number of columns is exact. -/
  cols_eq : read.cols = k
  /-- The numbered pivot is read correctly. -/
  row_eq : ∀ j : Fin k, read.row j = (finProdFinEquiv (rows j)).val
  /-- The selected minor is the identity. -/
  identity : B.submatrix rows id = 1
  /-- The numbers of the pivot rows are strictly increasing. -/
  ordered : StrictMono fun j => finProdFinEquiv (rows j)
  /-- Entries preceding the pivot vanish. -/
  zero_above : ∀ i j, finProdFinEquiv i < finProdFinEquiv (rows j) → B i j = 0
  /-- The entry reader uses the stipulated width and intrinsic dimension cap. -/
  entry : ∀ (i : Fin s × Fin (2 * l)) (j : Fin k), ∃ X, X.dim ≤ R ∧ X.dim ≤ d ∧
    IsCanonOf 0 X (skewInc _ _ (B i j)) ∧
    read.ent (finProdFinEquiv i).val j.val = canonCode F z g d X

/-- The coded test is equivalent to the interior condition for the represented lattice. -/
theorem windowBasisInteriorS_iff {F : FieldCode} {z : List Bool} {g d R s l k : ℕ}
    {B : Matrix (Fin s × Fin (2 * l)) (Fin k) (SkewD (F.K z) g)}
    {rows : Fin k → Fin s × Fin (2 * l)} {read : WindowBasisRead}
    (hl : 0 < l) (h : WindowBasisSpec F z g d R B rows read) :
    windowBasisInteriorS F z read g d s l = true ↔
      IsInterior l (winPre l (LinearMap.range (mulVecRight B))) := by
  rw [windowBasisInteriorS, h.cols_eq]
  refine windowInteriorCanonS_iff F hl B rows h.identity read.ent read.row h.row_eq fun i j => ?_
  obtain ⟨X, -, hx, hs, he⟩ := h.entry i j
  exact ⟨X, hx, hs, he⟩

/-- A first-slot order fits the signed interval of a positive window. -/
theorem abs_windowBasisOrder_le (read : WindowBasisRead) {l : ℕ} (hl : 0 < l) (i : ℕ) :
    |windowBasisOrder read l i| ≤ (l : ℤ) := by
  have hp : windowFirstSlot read.row l read.cols i < 2 * l :=
    Nat.mod_lt _ (by omega)
  rw [windowBasisOrder, abs_le]
  constructor <;> omega

end Counting.OptFP
