module

public import SchubertCounting.FPPolynomials.DetMath
public import SchubertCounting.FPLinearAlgebra.GaussJordanFP
public import SchubertCounting.FPLinearAlgebra.ExtCodeArith
public import SchubertCounting.FPPolynomials.CodesFP

/-!
# The determinant over a coded field in polynomial time

`FPPolynomials.detS` computes the determinant of a square matrix over a `FieldCode` from its
code: it runs the Gauss–Jordan elimination on codes (`FPLinearAlgebra.FieldCode.gjColS`) and
keeps in front the code of the product of the factors `± p` of the pivots
(`FPPolynomials.detRun`). It returns this product if the run finds `n` pivots, and the code of
`0` otherwise.

## Main results

* `FPPolynomials.detRunS_matEnc`: **the run on codes computes `FPPolynomials.detRun`.**
* `FPPolynomials.detRunS_FP`: it is polynomial-time.
-/

@[expose] public section

namespace FPPolynomials

open Complexity LinearProgramming FPLinearAlgebra

variable (F : FieldCode)

/-- The factor `± p` of column `c` on codes: the pivot, negated if two rows are exchanged. -/
def detFacS (z : List Bool) (n c : ℕ) (ms : List Bool) : List Bool :=
  if F.rowStartS z ms n n c = F.pivRowS z ms n n c then F.ent z ms n (F.pivRowS z ms n n c) c
  else F.negC z (F.ent z ms n (F.pivRowS z ms n n c) c)

/-- One column of the elimination on codes: the code of the product of the factors, then the
code of the matrix. -/
def detColS (z : List Bool) (n c : ℕ) (s : List Bool) : List Bool :=
  (if F.pivRowS z (s.drop (F.w z)) n n c < n then
      fitTo (F.w z) (F.mul z (blockOf (F.w z) s 0) (detFacS F z n c (s.drop (F.w z))))
    else blockOf (F.w z) s 0) ++ F.gjColS z n n c (s.drop (F.w z))

/-- The elimination on codes from the code of `1` and the code of the matrix. -/
def detRunS (z : List Bool) (n : ℕ) (ms : List Bool) : List Bool :=
  loopN (fun c s => detColS F z n c s) n (F.one z ++ ms)

/-- **The determinant on codes**, from the code of an `n × n` matrix. -/
def detS (z : List Bool) (n : ℕ) (ms : List Bool) : List Bool :=
  if F.rowStartS z ((detRunS F z n ms).drop (F.w z)) n n n = n then
    blockOf (F.w z) (detRunS F z n ms) 0
  else F.zero z

/-- The code of a factor and a matrix. -/
noncomputable def dEnc (z : List Bool) (n : ℕ) (s : F.K z × (ℕ → ℕ → F.K z)) : List Bool :=
  F.enc z s.1 ++ F.matEnc z s.2 n n

variable {F} {z : List Bool} {n : ℕ}

/-- The factor part of the code. -/
theorem head_dEnc (s : F.K z × (ℕ → ℕ → F.K z)) : blockOf (F.w z) (dEnc F z n s) 0 = F.enc z s.1 :=
  blockOf_head (F.length_enc _ _) _

/-- The matrix part of the code. -/
theorem drop_dEnc (s : F.K z × (ℕ → ℕ → F.K z)) :
    (dEnc F z n s).drop (F.w z) = F.matEnc z s.2 n n :=
  List.drop_left' (F.length_enc _ _)

/-- The factor of a column on codes. -/
theorem detFacS_matEnc {M : ℕ → ℕ → F.K z} {c : ℕ} (hc : c < n) (hp : pivRow M n c < n) :
    detFacS F z n c (F.matEnc z M n n) =
      F.enc z (swapSign (rowStart M n c) (pivRow M n c) * M (pivRow M n c) c) := by
  unfold detFacS swapSign
  rw [F.rowStartS_matEnc hc.le, F.pivRowS_matEnc hc, F.ent_matEnc hp hc]
  split_ifs
  · rw [one_mul]
  · rw [F.negC_enc, neg_one_mul]

/-- **One column on codes** computes one column of `FPPolynomials.detRun`. -/
theorem detColS_dEnc {s : F.K z × (ℕ → ℕ → F.K z)} {c : ℕ} (hc : c < n) :
    detColS F z n c (dEnc F z n s) = dEnc F z n (detCol n c s) := by
  unfold detColS detCol
  rw [drop_dEnc, head_dEnc, F.pivRowS_matEnc hc, F.gjColS_matEnc hc]
  split_ifs with hp
  · rw [detFacS_matEnc hc hp, F.mul_enc, fitTo_of_length (F.length_enc _ _)]
    rfl
  · rfl

/-- **The run on codes** computes `FPPolynomials.detRun`. -/
theorem detRunS_matEnc (M : ℕ → ℕ → F.K z) :
    detRunS F z n (F.matEnc z M n n) = dEnc F z n (detRun n M) := by
  rw [detRunS, F.one_eq]
  exact loopN_semiconj (dEnc F z n) _ (fun c s => detCol n c s) (1, M) n fun _ hi =>
    detColS_dEnc hi

/-! ### Polynomial time -/

variable (F) {Z S : List Bool → List Bool} {Nn C : List Bool → ℕ} (hZ : Z ∈ FP) (hN : UnaryFn Nn)
include hZ hN

/-- The factor of a column on codes is polynomial-time. -/
theorem detFacS_FP (hS : S ∈ FP) (hC : UnaryFn C) :
    (fun q => detFacS F (Z q) (Nn q) (C q) (S q)) ∈ FP := by
  have hpr := F.pivRowS_unary hZ hS hN hN hC
  have he := F.ent_FP hZ hS hN hpr hC
  exact FPPred.ite_mem_FP (FPPred.eq (F.rowStartS_unary hZ hS hN hN hC) hpr) he (F.negC_FP hZ he)

/-- One column on codes is polynomial-time. -/
theorem detColS_FP (hS : S ∈ FP) (hC : UnaryFn C) :
    (fun q => detColS F (Z q) (Nn q) (C q) (S q)) ∈ FP := by
  have hw := F.w_unary.comp hZ
  have hD : (fun q => (S q).drop (F.w (Z q))) ∈ FP := drop_mem_FP hS hw
  have hA := blockOf_mem_FP hw hS (UnaryFn.const 0)
  exact Cobham.appendFn_mem_FP (FPPred.ite_mem_FP (FPPred.lt (F.pivRowS_unary hZ hD hN hN hC) hN)
    (fitTo_mem_FP hw (F.mul_FP hZ hA (detFacS_FP F hZ hN hD hC))) hA)
    (F.gjColS_FP hZ hD hN hN hC)

omit hZ hN in
/-- One column on codes keeps the length `w + n n w`. -/
theorem length_detColS (z : List Bool) (n c : ℕ) {s : List Bool}
    (hs : s.length = F.w z + n * n * F.w z) :
    (detColS F z n c s).length = F.w z + n * n * F.w z := by
  unfold detColS
  rw [List.length_append, F.length_gjColS _ _ _ _ (by rw [List.length_drop, hs]; omega)]
  split_ifs
  · rw [length_fitTo]
  · rw [length_blockOf]

/-- The run on codes is polynomial-time, on codes of length `n n w`. -/
theorem detRunS_FP (hS : S ∈ FP) (hlen : ∀ q, (S q).length = Nn q * Nn q * F.w (Z q)) :
    (fun q => detRunS F (Z q) (Nn q) (S q)) ∈ FP := by
  have hw := F.w_unary.comp hZ
  exact loopN_mem_FP (step := fun q c s => detColS F (Z q) (Nn q) c s)
    (detColS_FP F (mem_FP_comp ctx₂_mem_FP hZ) (hN.comp ctx₂_mem_FP)
      (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) UnaryFn.idx)
    (Cobham.appendFn_mem_FP (F.one_FP' hZ) hS) hN (hw.add ((hN.mul hN).mul hw))
    (fun q _ _ hs => length_detColS F _ _ _ hs)
    fun q => by rw [List.length_append, F.length_one, hlen]

end FPPolynomials
