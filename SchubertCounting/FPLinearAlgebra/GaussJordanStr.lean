module

public import SchubertCounting.FPLinearAlgebra.FieldCode
public import SchubertCounting.FPLinearAlgebra.GaussJordan

/-!
# Gauss–Jordan elimination on codes

The elimination of `FPLinearAlgebra.gjRun` written on the code of a matrix over a
`FPLinearAlgebra.FieldCode`: entries are read as blocks (`FieldCode.ent`), the searches for the
first row vanishing before column `c` and for the pivot row use the zero test on codes
(`FieldCode.rowStartS`, `FieldCode.pivRowS`), and the new entries are computed with the string
operations (`FieldCode.gjEntS`). On the code of a matrix every step computes the code of the
next matrix (`FieldCode.gjColS_matEnc`), so the string run computes the code of the run
(`FieldCode.gjRunS_matEnc`).

## Main definitions

* `FPLinearAlgebra.FieldCode.gjColS`, `FPLinearAlgebra.FieldCode.gjRunS`.

## Main results

* `FPLinearAlgebra.FieldCode.gjRunS_matEnc`: the string run computes the code of the run.
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

namespace FieldCode

variable (F : FieldCode)

/-- The code of entry `(a, b)` in the code `s` of a matrix with `n` columns. -/
def ent (z s : List Bool) (n a b : ℕ) : List Bool := blockOf (F.w z) s (a * n + b)

/-- `rowStart` on codes. -/
def rowStartS (z s : List Bool) (m n c : ℕ) : ℕ :=
  firstIdx (fun a => ∀ b < c, F.isZero z (F.ent z s n a b) = true) m

/-- `pivRow` on codes. -/
def pivRowS (z s : List Bool) (m n c : ℕ) : ℕ :=
  firstIdx (fun i => F.rowStartS z s m n c ≤ i ∧ F.isZero z (F.ent z s n i c) = false) m

/-- The quotient `M i b / M i c` on codes. -/
def quotS (z s : List Bool) (n i c b : ℕ) : List Bool :=
  F.mul z (F.ent z s n i b) (F.inv z (F.ent z s n i c))

/-- Entry `t` (row-major) of `gjStep` on codes. -/
def gjEntS (z s : List Bool) (n c r i t : ℕ) : List Bool :=
  fitTo (F.w z) (if t / n = r then F.quotS z s n i c (t % n)
    else F.sub z (F.ent z s n (swapIdx r i (t / n)) (t % n))
      (F.mul z (F.ent z s n (swapIdx r i (t / n)) c) (F.quotS z s n i c (t % n))))

/-- `gjCol` on codes. -/
def gjColS (z : List Bool) (m n c : ℕ) (s : List Bool) : List Bool :=
  if F.pivRowS z s m n c < m then
    (List.range (m * n)).flatMap (F.gjEntS z s n c (F.rowStartS z s m n c) (F.pivRowS z s m n c))
  else s

/-- `gjRun` on codes. -/
def gjRunS (z : List Bool) (m n : ℕ) (s : List Bool) : List Bool :=
  loopN (fun c => F.gjColS z m n c) n s

/-- A step on codes keeps the length `m n w`. -/
theorem length_gjColS (z : List Bool) (m n c : ℕ) {s : List Bool}
    (hs : s.length = m * n * F.w z) : (F.gjColS z m n c s).length = m * n * F.w z := by
  unfold gjColS
  split_ifs
  · exact length_flatMap_range_const _ _ _ fun _ => by simp [gjEntS]
  · exact hs

variable {F} {z : List Bool} {M : ℕ → ℕ → F.K z} {m n : ℕ}

/-- Entries of the code of a matrix. -/
theorem ent_matEnc {a b : ℕ} (ha : a < m) (hb : b < n) :
    F.ent z (F.matEnc z M m n) n a b = F.enc z (M a b) :=
  F.blockOf_matEnc z M ha hb

/-- `rowStart` on codes. -/
theorem rowStartS_matEnc {c : ℕ} (hc : c ≤ n) :
    F.rowStartS z (F.matEnc z M m n) m n c = rowStart M m c :=
  firstIdx_congr fun a ha => by
    refine forall₂_congr fun b hb => ?_
    rw [ent_matEnc ha (by omega), isZero_enc_iff]

/-- `pivRow` on codes. -/
theorem pivRowS_matEnc {c : ℕ} (hc : c < n) :
    F.pivRowS z (F.matEnc z M m n) m n c = pivRow M m c :=
  firstIdx_congr fun i hi => by
    rw [rowStartS_matEnc hc.le, ent_matEnc hi hc, F.isZero_enc, decide_eq_false_iff_not]

/-- An entry of a step on codes. -/
theorem gjEntS_matEnc {c r i t : ℕ} (hc : c < n) (hr : r < m) (hi : i < m) (ht : t < m * n) :
    F.gjEntS z (F.matEnc z M m n) n c r i t = F.enc z (gjStep M r i c (t / n) (t % n)) := by
  have hn : 0 < n := by omega
  have ha : t / n < m := (Nat.div_lt_iff_lt_mul hn).mpr ht
  have hb : t % n < n := Nat.mod_lt _ hn
  have hq : F.quotS z (F.matEnc z M m n) n i c (t % n) = F.enc z (M i (t % n) / M i c) := by
    rw [quotS, ent_matEnc hi hb, ent_matEnc hi hc, F.inv_enc, F.mul_enc, div_eq_mul_inv]
  unfold gjEntS gjStep
  split_ifs with h
  · rw [hq, fitTo_of_length (F.length_enc _ _)]
  · have hs := swapIdx_lt hr hi ha
    rw [hq, ent_matEnc hs hb, ent_matEnc hs hc, F.mul_enc, F.sub_enc,
      fitTo_of_length (F.length_enc _ _)]

/-- **A step on codes** computes the code of the next matrix. -/
theorem gjColS_matEnc {c : ℕ} (hc : c < n) :
    F.gjColS z m n c (F.matEnc z M m n) = F.matEnc z (gjCol m c M) m n := by
  unfold gjColS gjCol
  rw [pivRowS_matEnc hc, rowStartS_matEnc hc.le]
  split_ifs with h
  · have hr : rowStart M m c < m := lt_of_le_of_lt (pivRow_spec h).1 h
    unfold matEnc
    exact List.flatMap_congr fun t ht => gjEntS_matEnc hc hr h (List.mem_range.mp ht)
  · rfl

/-- **The run on codes** computes the code of the run. -/
theorem gjRunS_matEnc : F.gjRunS z m n (F.matEnc z M m n) = F.matEnc z (gjRun m n M) m n :=
  loopN_semiconj (fun M => F.matEnc z M m n) (fun c => F.gjColS z m n c) (gjCol m) M n
    fun _ hc => gjColS_matEnc hc

end FieldCode

end FPLinearAlgebra
