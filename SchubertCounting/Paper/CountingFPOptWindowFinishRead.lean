module

public import SchubertCounting.Paper.CountingFPOptWindowInteriorCanon
public import SchubertCounting.Paper.CountingFPOptWindowReturnFP

/-!
# Reading a normalized window basis

The interior test, first pivot search and return coefficient sum all read the same
normalized matrix. The reader exposes its column count, its pivot rows and its canonical
entries.
-/

@[expose] public section

namespace Counting.OptFP

open CanonFP Complexity FPLinearAlgebra LinearProgramming SkewFP

/-- The columns, numbered pivots and canonical entries of a normalized window basis. -/
structure WindowBasisRead where
  /-- The number of basis columns. -/
  cols : ℕ
  /-- Return the numbered pivot row of a column. -/
  row : ℕ → ℕ
  /-- Return a canonical matrix entry. -/
  ent : ℕ → ℕ → List Bool

/-- Polynomial-time readers for the normalized window basis. -/
structure WindowBasisReadFP (B : List Bool → WindowBasisRead) : Prop where
  /-- The column count is in unary. -/
  cols : UnaryFn fun w => (B w).cols
  /-- The pivot row can be queried in unary. -/
  row : UnaryFn fun w => (B (pairFst w)).row (pairSnd w).length
  /-- A canonical entry is a polynomial-time string. -/
  ent : EntriesFP fun w => (B w).ent

/-- Query a pivot row at a computed input and column index. -/
theorem WindowBasisReadFP.row_comp {B : List Bool → WindowBasisRead} (hB : WindowBasisReadFP B)
    {Z : List Bool → List Bool} {J : List Bool → ℕ} (hZ : Z ∈ FP) (hJ : UnaryFn J) :
    UnaryFn fun w => (B (Z w)).row (J w) :=
  (hB.row.comp (mem_FP_pair hZ (hJ.replicate_mem_FP true))).of_eq fun w => by simp

/-- The reduced basis satisfies both parts of the interior test for its side. -/
def windowBasisInteriorS (F : FieldCode) (z : List Bool) (B : WindowBasisRead)
    (g d s l : ℕ) : Bool :=
  windowInteriorCanonS F z B.ent B.row g d s l B.cols

/-- The finished window is interior on both sides. -/
def windowFinishInteriorS (F : FieldCode) (z : List Bool) (B C : WindowBasisRead)
    (g d s l : ℕ) : Bool :=
  windowBasisInteriorS F z B g d s l && windowBasisInteriorS F z C g d s l

/-- The interior test on one side is polynomial time. -/
theorem windowBasisInteriorS_FP {F : FieldCode} {Z : List Bool → List Bool}
    {B : List Bool → WindowBasisRead} {G D S L : List Bool → ℕ}
    (hZ : Z ∈ FP) (hB : WindowBasisReadFP B)
    (hG : UnaryFn G) (hD : UnaryFn D) (hS : UnaryFn S) (hL : UnaryFn L) :
    (fun w => [windowBasisInteriorS F (Z w) (B w) (G w) (D w) (S w) (L w)]) ∈ FP :=
  windowInteriorCanonS_FP F hZ hB.ent hG hD hS hL hB.cols hB.row_comp

/-- The order of the first pivot is its degree slot minus the window half-width. -/
def windowBasisOrder (B : WindowBasisRead) (l i : ℕ) : ℤ :=
  (windowFirstSlot B.row l B.cols i : ℤ) - l

/-- The first pivot slot is computed in unary. -/
theorem windowBasisSlot_unary {B : List Bool → WindowBasisRead} {L I : List Bool → ℕ}
    (hB : WindowBasisReadFP B) (hL : UnaryFn L) (hI : UnaryFn I) :
    UnaryFn fun w => windowFirstSlot (B w).row (L w) (B w).cols (I w) :=
  (hB.row_comp id_mem_FP (windowFirstCol_unary hL hB.cols hI hB.row)).mod
    ((UnaryFn.const 2).mul hL)

variable {F : FieldCode} {G D : List Bool → ℕ} (O : CanonOps F G D)

/-- A canonical entry of one side's rational return factor. -/
def windowBasisReturnS (z : List Bool) (B : WindowBasisRead) (l i j : ℕ) : List Bool :=
  windowReturnEntryS O z B.ent B.row l B.cols i j

/-- Read an already normalized system with its given pivots. -/
def windowSystemReads (z σ : List Bool) (rows : ℕ → ℕ) (m p q : ℕ) : WindowBasisRead :=
  ⟨q, rows, O.outputEntryS z σ m p q⟩

end Counting.OptFP
