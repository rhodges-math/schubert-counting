module

public import SchubertCounting.FPFields.TowerCoordinateBlocks
public import SchubertCounting.FPFields.TrialScalars

/-! # Binary coordinate tables for the fixed field tower -/

@[expose] public section

namespace Counting

open Complexity FPFields FPLinearAlgebra LinearProgramming

/-- A binary field table and polynomial-time access to its width and entries. -/
structure FoldedFieldTable where
  /-- Absolute degree over the binary field. -/
  dim : List Bool → ℕ
  /-- Coordinate multiplication table. -/
  table : List Bool → List Bool
  /-- The absolute degree is positive. -/
  dim_pos : ∀ z, 0 < dim z
  /-- The absolute degree is polynomial-time in unary. -/
  dim_unary : UnaryFn dim
  /-- The multiplication table is polynomial-time. -/
  table_FP : table ∈ FP

namespace FoldedFieldTable

/-- The constant characteristic given to the table operations. -/
abbrev prime (_ : List Bool) : ℕ := 2

/-- The characteristic `2` is prime. -/
instance prime_fact (z : List Bool) : Fact (prime z).Prime := ⟨Nat.prime_two⟩

variable (A B : FoldedFieldTable)

/-- The field arithmetic associated with the table. -/
noncomputable abbrev code : FieldCode :=
  robCode prime A.dim A.table A.dim_pos (UnaryFn.const 2) A.dim_unary A.table_FP

/-- The scalar field of the coordinate basis. -/
noncomputable instance binaryAlgebra (z : List Bool) : Algebra (ZMod 2) (A.code.K z) :=
  inferInstanceAs (Algebra (ZMod 2) (GaloisField 2 (robDeg prime A.dim A.table z)))

/-- Validity of the input multiplication table. -/
abbrev Valid (z : List Bool) : Prop := ValidTab 2 (A.dim z) (A.table z)

/-- The distinguished coordinate basis of a valid table. -/
noncomputable abbrev absoluteBasis {z : List Bool} (hv : A.Valid z) :
    Module.Basis (Fin (A.dim z)) (ZMod 2) (A.code.K z) :=
  robBasis (P := prime) (Nn := A.dim) (T := A.table) (z := z) hv

/-- For a valid table the encoded elements are their coordinate columns. -/
theorem enc_of_valid {z : List Bool} (hv : A.Valid z) (x : A.code.K z) :
    A.code.enc z x = eltEnc 2 (A.absoluteBasis hv) x :=
  robEnc_of_valid (P := prime) (Nn := A.dim) (T := A.table) (z := z) hv x

private theorem basis_one {z : List Bool} (hv : A.Valid z) :
    bv (A.absoluteBasis hv) 0 = 1 :=
  robBasis_one (P := prime) (Nn := A.dim) (T := A.table) (z := z) hv

private theorem basis_table {z : List Bool} (hv : A.Valid z) :
    A.table z = tabEnc 2 (A.dim z) (tabOf (A.absoluteBasis hv)) :=
  robBasis_tab (P := prime) (Nn := A.dim) (T := A.table) (z := z) hv

/-- The table constructed by extending the current field by a given nonzero relative degree. -/
noncomputable def tower (H : List Bool → ℕ) (hH : UnaryFn H) : FoldedFieldTable where
  dim z := max 1 (H z) * A.dim z
  table := towerTable prime A.dim H A.table (UnaryFn.const 2) A.dim_pos A.dim_unary hH
  dim_pos z := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (A.dim_pos z)
  dim_unary := ((UnaryFn.const 1).max hH).mul A.dim_unary
  table_FP := towerTable_FP prime A.dim H A.table (UnaryFn.const 2) A.dim_pos A.dim_unary hH
    A.table_FP

/-- The tower preserves validity. -/
theorem tower_valid (H : List Bool → ℕ) (hH : UnaryFn H) {z : List Bool} (hv : A.Valid z) :
    (A.tower H hH).Valid z :=
  towerTable_valid prime A.dim H A.table (UnaryFn.const 2) A.dim_pos A.dim_unary hH z hv

/-- Each tower inclusion preserves the ordered coordinate blocks. -/
theorem tower_embedding (H : List Bool → ℕ) (hH : UnaryFn H) {z : List Bool} (hv : A.Valid z) :
    ∃ e : CoordEmbedding (A.absoluteBasis hv)
        ((A.tower H hH).absoluteBasis (A.tower_valid H hH hv)),
      e.HasBasisBlocks := by
  let C := A.tower H hH
  let hc : C.Valid z := A.tower_valid H hH hv
  let b := A.absoluteBasis hv
  let c := C.absoluteBasis hc
  have hb : bv b 0 = 1 := A.basis_one hv
  have hc1 : bv c 0 = 1 := C.basis_one hc
  have htc : C.table z = tabEnc 2 (C.dim z) (tabOf c) := C.basis_table hc
  obtain ⟨d, e, he, hd, ht⟩ := towerTable_blocks prime A.dim H A.table (UnaryFn.const 2)
    A.dim_pos A.dim_unary hH z b hb (A.basis_table hv)
  let E := CoordEmbedding.ofTable hd hc1 (ht.symm.trans htc)
  have hE := CoordEmbedding.ofTable_hasBasisBlocks hd hc1 (ht.symm.trans htc)
  have hD : A.dim z ≤ C.dim z :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  exact ⟨e.comp E hD, e.comp_hasBasisBlocks E he hE
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) rfl hD⟩

/-- A valid table of absolute degree d contains exactly 2^d elements. -/
theorem card_code {z : List Bool} (hv : A.Valid z) : Nat.card (A.code.K z) = 2 ^ A.dim z := by
  rw [Nat.card_congr (A.absoluteBasis hv).equivFun.toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The trial scalar associated with its binary coordinate digits. -/
noncomputable def trial {z : List Bool} (hv : A.Valid z) (i : ℕ) : A.code.K z :=
  trialElt (A.absoluteBasis hv) i

/-- The trial scalar is exactly the binary coordinate code. -/
theorem trial_enc {z : List Bool} (hv : A.Valid z) (i : ℕ) :
    trialS 2 (A.dim z) i = A.code.enc z (A.trial hv i) :=
  (trialS_enc (A.absoluteBasis hv) i).trans (A.enc_of_valid hv _).symm

/-- An absolute basis vector is represented by its coordinate unit vector. -/
theorem basis_enc {z : List Bool} (hv : A.Valid z) {j : ℕ} (hj : j < A.dim z) :
    unitS 2 (A.dim z) j = A.code.enc z (bv (A.absoluteBasis hv) j) :=
  (unitS_eq (A.absoluteBasis hv) hj).trans (A.enc_of_valid hv _).symm

/-- The code for a scalar embedding just pads the coordinates. -/
theorem lift_enc {z : List Bool} (ha : A.Valid z) (hb : B.Valid z)
    (e : CoordEmbedding (A.absoluteBasis ha) (B.absoluteBasis hb))
    (hDim : A.dim z ≤ B.dim z) (x : A.code.K z) :
    liftCoords 2 (A.dim z) (B.dim z) (A.code.enc z x) = B.code.enc z (e.hom x) := by
  rw [A.enc_of_valid ha, B.enc_of_valid hb]
  exact liftCoords_enc e hDim x

/-- The basis vector just beyond the old coordinates lies outside the embedded field. -/
theorem basis_not_mem {z : List Bool} (ha : A.Valid z) (hb : B.Valid z)
    (e : CoordEmbedding (A.absoluteBasis ha) (B.absoluteBasis hb))
    (hDim : A.dim z < B.dim z) :
    bv (B.absoluteBasis hb) (A.dim z) ∉ Set.range e.hom := by
  rintro ⟨x, hx⟩
  have he := e.crd_hom x (A.dim z)
  rw [hx, ite_eq_right (lt_irrefl _)] at he
  have hn : crd (B.absoluteBasis hb) (bv (B.absoluteBasis hb) (A.dim z)) (A.dim z) = 1 := by
    simp [bv, crd, hDim]
  exact one_ne_zero (hn.symm.trans he)

/-- Coded prime Frobenius iterated d times equals the 2^d power map. -/
theorem frob_enc {z : List Bool} (hv : A.Valid z) (x : A.code.K z) (d : ℕ) :
    tfrob 2 (A.dim z) (A.table z) (A.code.enc z x) d = A.code.enc z (x ^ (2 ^ d)) := by
  let b := A.absoluteBasis hv
  rw [A.enc_of_valid hv, A.enc_of_valid hv]
  calc
    _ = tfrob 2 (A.dim z) (tabEnc 2 (A.dim z) (tabOf b)) (eltEnc 2 b x) d :=
      congrArg (fun t => tfrob 2 (A.dim z) t (eltEnc 2 b x) d) (A.basis_table hv)
    _ = _ := tfrob_enc b (A.dim_pos z) (A.basis_one hv) x d

end FoldedFieldTable
end Counting
