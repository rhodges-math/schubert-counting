module

public import SchubertCounting.FPLinearAlgebra.FieldCode
public import SchubertCounting.LinearProgramming.Vectors.Loop

/-!
# Additive arithmetic on the codes of a field

For a `FPLinearAlgebra.FieldCode` `F`, negation and addition on codes are written with the
subtraction of `F` (`-a = 0 - a`, `a + b = a - (0 - b)`), and the sum of `k` codes is a loop of
`k` additions (`FPLinearAlgebra.FieldCode.sumC`). Each addition is fitted to the width `w z`,
so the loop is polynomial-time on all strings, and on codes it computes the code of the sum.

## Main definitions

* `FPLinearAlgebra.FieldCode.negC`, `FPLinearAlgebra.FieldCode.addC`,
  `FPLinearAlgebra.FieldCode.sumC`.

## Main results

* `FPLinearAlgebra.FieldCode.sumC_enc`: the sum on codes is the code of the sum.
* `FPLinearAlgebra.FieldCode.sumC_FP`: the sum over a polynomial-time range is polynomial-time.
-/

@[expose] public section

namespace FPLinearAlgebra

open Complexity LinearProgramming

namespace FieldCode

variable (F : FieldCode)

/-- Negation on codes: `0 - a`. -/
def negC (z x : List Bool) : List Bool := F.sub z (F.zero z) x

/-- Addition on codes: `a - (0 - b)`. -/
def addC (z x y : List Bool) : List Bool := F.sub z x (F.negC z y)

/-- The sum of the codes `g 0, …, g (k - 1)`: `k` additions to the code of `0`, each fitted to
the width `w z`. -/
def sumC (z : List Bool) (g : ℕ → List Bool) (k : ℕ) : List Bool :=
  loopN (fun i acc => fitTo (F.w z) (F.addC z acc (g i))) k (F.zero z)

/-- The code of `0` has the width of the codes. -/
theorem length_zero (z : List Bool) : (F.zero z).length = F.w z := by
  rw [F.zero_eq, F.length_enc]

/-- The code of `1` has the width of the codes. -/
theorem length_one (z : List Bool) : (F.one z).length = F.w z := by
  rw [F.one_eq, F.length_enc]

/-- A sum of codes has the width of the codes. -/
theorem length_sumC (z : List Bool) (g : ℕ → List Bool) (k : ℕ) :
    (F.sumC z g k).length = F.w z :=
  length_loopN (fun _ _ _ => length_fitTo _ _) (F.length_zero z) k

/-- **Negation on codes.** -/
theorem negC_enc (z : List Bool) (a : F.K z) : F.negC z (F.enc z a) = F.enc z (-a) := by
  rw [negC, F.zero_eq, F.sub_enc, zero_sub]

/-- **Addition on codes.** -/
theorem addC_enc (z : List Bool) (a b : F.K z) :
    F.addC z (F.enc z a) (F.enc z b) = F.enc z (a + b) := by
  rw [addC, negC_enc, F.sub_enc, sub_neg_eq_add]

/-- **The sum on codes** is the code of the sum. -/
theorem sumC_enc (z : List Bool) {g : ℕ → List Bool} {h : ℕ → F.K z} :
    ∀ {k : ℕ}, (∀ i < k, g i = F.enc z (h i)) →
      F.sumC z g k = F.enc z (∑ i ∈ Finset.range k, h i)
  | 0, _ => by rw [Finset.sum_range_zero, ← F.zero_eq]; rfl
  | k + 1, hg => by
    show fitTo (F.w z) (F.addC z (F.sumC z g k) (g k)) = _
    rw [sumC_enc z fun i hi => hg i (by omega), hg k (by omega), addC_enc,
      fitTo_of_length (F.length_enc _ _), Finset.sum_range_succ]

/-- The code of `0` is polynomial-time in a polynomial-time context. -/
theorem zero_FP' {Z : List Bool → List Bool} (hZ : Z ∈ FP) : (fun q => F.zero (Z q)) ∈ FP :=
  mem_FP_comp hZ F.zero_FP

/-- The code of `1` is polynomial-time in a polynomial-time context. -/
theorem one_FP' {Z : List Bool → List Bool} (hZ : Z ∈ FP) : (fun q => F.one (Z q)) ∈ FP :=
  mem_FP_comp hZ F.one_FP

/-- Negation on codes is polynomial-time. -/
theorem negC_FP {Z X : List Bool → List Bool} (hZ : Z ∈ FP) (hX : X ∈ FP) :
    (fun q => F.negC (Z q) (X q)) ∈ FP :=
  F.sub_FP hZ (F.zero_FP' hZ) hX

/-- Addition on codes is polynomial-time. -/
theorem addC_FP {Z X Y : List Bool → List Bool} (hZ : Z ∈ FP) (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun q => F.addC (Z q) (X q) (Y q)) ∈ FP :=
  F.sub_FP hZ hX (F.negC_FP hZ hY)

/-- **A sum of codes over a polynomial-time range is polynomial-time.** The summand `g q i` is
computed from `pair q (1^i)`. -/
theorem sumC_FP {Z : List Bool → List Bool} {Kk : List Bool → ℕ} {g : List Bool → ℕ → List Bool}
    (hZ : Z ∈ FP) (hK : UnaryFn Kk) (hg : (fun y => g (pairFst y) (pairSnd y).length) ∈ FP) :
    (fun q => F.sumC (Z q) (g q) (Kk q)) ∈ FP := by
  have hg' : (fun y => g (pairFst (pairFst y)) (pairSnd y).length) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp (mem_FP_pair ctx₂_mem_FP (UnaryFn.idx.replicate_mem_FP true)) hg)
      fun y => by simp
  have hZ2 : (fun y => Z (pairFst (pairFst y))) ∈ FP := mem_FP_comp ctx₂_mem_FP hZ
  exact loopN_mem_FP (step := fun q i acc => fitTo (F.w (Z q)) (F.addC (Z q) acc (g q i)))
    (fitTo_mem_FP (F.w_unary.comp hZ2)
      (F.addC_FP hZ2 (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) hg'))
    (F.zero_FP' hZ) hK (F.w_unary.comp hZ) (fun _ _ _ _ => length_fitTo _ _)
    fun q => F.length_zero (Z q)

end FieldCode

end FPLinearAlgebra
