module

public import SchubertCounting.FPPolynomials.Codes

/-!
# Polynomial-time operations on codes of polynomials

The coefficientwise operations and the truncated product of `FPPolynomials.Codes` are
polynomial-time when their arguments are (`FPPolynomials.addP_FP`, …,
`FPPolynomials.mulP_FP`). This file also reads the parts of a string made of several codes of
`N` coefficients (`FPPolynomials.partP`), the form of the states of the loops of this library.

## Main results

* `FPPolynomials.mulP_FP`: the truncated product is polynomial-time.
* `FPPolynomials.partP_head`, `FPPolynomials.partP_tail`: reading the parts of a state.
-/

@[expose] public section

namespace FPPolynomials

open Complexity LinearProgramming FPLinearAlgebra

/-- Part `i` of a string made of codes of `N` coefficients. -/
def partP (F : FieldCode) (z : List Bool) (N : ℕ) (s : List Bool) (i : ℕ) : List Bool :=
  blockOf (N * F.w z) s i

/-- The first block of width `W` of `A ++ D` is `A`, for `A` of length `W`. -/
theorem blockOf_head {W : ℕ} {A : List Bool} (hA : A.length = W) (D : List Bool) :
    blockOf W (A ++ D) 0 = A := by
  rw [blockOf, Nat.zero_mul, List.drop_zero, List.append_assoc,
    List.take_left' hA]

/-- The blocks of width `W` of `A ++ D` after the first are those of `D`. -/
theorem blockOf_tail {W : ℕ} {A : List Bool} (hA : A.length = W) (D : List Bool) (i : ℕ) :
    blockOf W (A ++ D) (i + 1) = blockOf W D i := by
  rw [blockOf, blockOf, Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop,
    List.drop_left' hA]

/-- A string of length `W` is its own first block of width `W`. -/
theorem blockOf_self {W : ℕ} {A : List Bool} (hA : A.length = W) : blockOf W A 0 = A := by
  simpa using blockOf_head hA []

variable (F : FieldCode) {Z X Y A : List Bool → List Bool} {Nn Kk : List Bool → ℕ}

/-- Reading a part is polynomial-time. -/
theorem partP_FP {S : List Bool → List Bool} {I : List Bool → ℕ} (hZ : Z ∈ FP) (hN : UnaryFn Nn)
    (hS : S ∈ FP) (hI : UnaryFn I) : (fun q => partP F (Z q) (Nn q) (S q) (I q)) ∈ FP :=
  blockOf_mem_FP (hN.mul (F.w_unary.comp hZ)) hS hI

variable (hZ : Z ∈ FP) (hN : UnaryFn Nn)
include hZ hN

/-- The coefficientwise sum is polynomial-time. -/
theorem addP_FP (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun q => addP F (Z q) (Nn q) (X q) (Y q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  exact flatMap_range_mem_FP' hN (fitTo_mem_FP (F.w_unary.comp hZ1) (F.addC_FP hZ1
    (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx)
    (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hY) UnaryFn.idx)))

/-- The coefficientwise difference is polynomial-time. -/
theorem subP_FP (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun q => subP F (Z q) (Nn q) (X q) (Y q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  exact flatMap_range_mem_FP' hN (fitTo_mem_FP (F.w_unary.comp hZ1) (F.sub_FP hZ1
    (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx)
    (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hY) UnaryFn.idx)))

/-- The scalar multiple is polynomial-time. -/
theorem smulP_FP (hA : A ∈ FP) (hX : X ∈ FP) :
    (fun q => smulP F (Z q) (Nn q) (A q) (X q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  exact flatMap_range_mem_FP' hN (fitTo_mem_FP (F.w_unary.comp hZ1) (F.mul_FP hZ1
    (mem_FP_comp pairFst_mem_FP hA) (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hX) UnaryFn.idx)))

/-- Multiplication by `X^k` is polynomial-time. -/
theorem shiftP_FP (hK : UnaryFn Kk) (hX : X ∈ FP) :
    (fun q => shiftP F (Z q) (Nn q) (Kk q) (X q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  have hK1 := hK.comp pairFst_mem_FP
  exact flatMap_range_mem_FP' hN (FPPred.ite_mem_FP (FPPred.le hK1 UnaryFn.idx)
    (F.blk_FP hZ1 (mem_FP_comp pairFst_mem_FP hX) (UnaryFn.idx.sub hK1)) (F.zero_FP' hZ1))

/-- The monomial is polynomial-time. -/
theorem monoP_FP (hK : UnaryFn Kk) (hA : A ∈ FP) :
    (fun q => monoP F (Z q) (Nn q) (Kk q) (A q)) ∈ FP := by
  have hZ1 : (fun y => Z (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP hZ
  exact flatMap_range_mem_FP' hN (FPPred.ite_mem_FP
    (FPPred.eq UnaryFn.idx (hK.comp pairFst_mem_FP))
    (fitTo_mem_FP (F.w_unary.comp hZ1) (mem_FP_comp pairFst_mem_FP hA)) (F.zero_FP' hZ1))

/-- **The truncated product is polynomial-time.** -/
theorem mulP_FP (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun q => mulP F (Z q) (Nn q) (X q) (Y q)) ∈ FP := by
  have hZ2 : (fun y => Z (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hZ
  have hterm : (fun y => F.mul (Z (pairFst (pairFst y)))
      (F.blk (Z (pairFst (pairFst y))) (X (pairFst (pairFst y))) (pairSnd y).length)
      (F.blk (Z (pairFst (pairFst y))) (Y (pairFst (pairFst y)))
        ((pairSnd (pairFst y)).length - (pairSnd y).length))) ∈ FP :=
    F.mul_FP hZ2 (F.blk_FP hZ2 (mem_FP_comp ctx₂_mem_FP hX) UnaryFn.idx)
      (F.blk_FP hZ2 (mem_FP_comp ctx₂_mem_FP hY) (UnaryFn.idxOuter.sub UnaryFn.idx))
  have hsum := F.sumC_FP (Z := fun y₀ => Z (pairFst y₀))
    (Kk := fun y₀ => (pairSnd y₀).length + 1)
    (g := fun y₀ i => F.mul (Z (pairFst y₀)) (F.blk (Z (pairFst y₀)) (X (pairFst y₀)) i)
      (F.blk (Z (pairFst y₀)) (Y (pairFst y₀)) ((pairSnd y₀).length - i)))
    (mem_FP_comp pairFst_mem_FP hZ) (UnaryFn.idx.add (UnaryFn.const 1)) hterm
  exact flatMap_range_mem_FP' hN hsum

end FPPolynomials
