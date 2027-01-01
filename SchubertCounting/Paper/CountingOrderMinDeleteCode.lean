module

public import SchubertCounting.Paper.CountingOrderMinDelete
public import SchubertCounting.Paper.CountingFixedJoinDetPrefixRead

/-!
# The code of the pencil with one row and one column deleted

The coefficient matrices of a pencil of size `n` are stored entry by entry, letter by letter.
`deleteCodeS` reads the coefficient matrices of the pencil with row `c` and column `r` deleted
from that code, in polynomial time. This is the deletion step of the algorithm for the minimum
normalized determinant order.

* `deleteCodeS`: the code of the pencil without row `c` and column `r`.
* `deleteCodeS_enc`: it is the code of `deletePencil`.
* `deleteCodeS_FP`: it is computed in polynomial time.
* `length_productAffineCode`: the length of the code of a pencil.
-/

@[expose] public section

namespace Counting.OrderMin

open Matrix FPLinearAlgebra LinearProgramming Complexity FixedJoin SkewFP

variable (F : FieldCode)

/-- The index `i` of a list with the entry `c` removed, as an index of the full list. -/
def skipIdx (c i : ℕ) : ℕ := if i < c then i else i + 1

/-- Skipping `c` is the value of `Fin.succAbove c`. -/
theorem skipIdx_succAbove {n : ℕ} (c : Fin (n + 1)) (i : Fin n) :
    skipIdx c.val i.val = (c.succAbove i).val := by
  unfold skipIdx Fin.succAbove
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (Fin.lt_def.mpr (by simpa using h₁)) h₂
  · exact absurd (by simpa [Fin.lt_def] using h₂) h₁
  · rfl

/-- **The code of the pencil with row `c` and column `r` deleted**, for `L` coefficient matrices
of size `n`. -/
def deleteCodeS (z A : List Bool) (L n c r : ℕ) : List Bool :=
  let m := n - 1
  (List.range (L * (m * m))).flatMap fun t =>
    fitTo (F.w z) (affineCoefficientS F z A n (t / (m * m)) (skipIdx c (t % (m * m) / m))
      (skipIdx r (t % (m * m) % m)))

variable {F} {z : List Bool} {l r n : ℕ}

/-- **The deleted code is the code of the deleted pencil.** -/
theorem deleteCodeS_enc (C : Option (Fin l ⊕ Fin r) → Matrix (Fin (n + 1)) (Fin (n + 1)) (F.K z))
    (c r' : Fin (n + 1)) :
    deleteCodeS F z (productAffineCode F C) (l + r + 1) (n + 1) c.val r'.val =
      productAffineCode F (deletePencil C c r') := by
  unfold deleteCodeS
  conv_rhs => unfold productAffineCode FPNormRank.subCode
  simp only [Nat.add_sub_cancel]
  refine List.flatMap_congr fun t ht => ?_
  have ht' : t < (l + r + 1) * (n * n) := List.mem_range.mp ht
  have hL : t / (n * n) < l + r + 1 := div_lt_of_lt_mul' ht'
  have ht'' : t % (n * n) < n * n := mod_lt_of_lt_mul' ht'
  have hi : t % (n * n) / n < n := div_lt_of_lt_mul' ht''
  have hj : t % (n * n) % n < n := mod_lt_of_lt_mul' ht''
  let i : Fin n := ⟨t % (n * n) / n, hi⟩
  let k : Fin n := ⟨t % (n * n) % n, hj⟩
  let a : Fin (l + r + 1) := ⟨t / (n * n), hL⟩
  change fitTo (F.w z) (affineCoefficientS F z (productAffineCode F C) (n + 1) a.val
      (skipIdx c.val i.val) (skipIdx r'.val k.val)) = _
  rw [skipIdx_succAbove, skipIdx_succAbove,
    affineCoefficientS_productAffineCode F C a (c.succAbove i) (r'.succAbove k),
    fitTo_of_length (F.length_enc _ _)]
  change _ = F.enc z (FPNormRank.yAt ((deletePencil C c r') ∘ productAffineLetterEnum l r)
    a.val i.val k.val)
  rw [FPNormRank.yAt, dite_eq_left (show a.val < l + r + 1 ∧ i.val < n ∧ k.val < n from
    ⟨hL, hi, hj⟩)]
  rfl

/-- **The length of the code of a pencil**: one code word per entry of each coefficient
matrix. -/
theorem length_productAffineCode {s : ℕ}
    (C : Option (Fin l ⊕ Fin r) → Matrix (Fin s) (Fin s) (F.K z)) :
    (productAffineCode F C).length = (l + r + 1) * (s * s) * F.w z := by
  unfold productAffineCode FPNormRank.subCode
  simp only [List.length_flatMap, F.length_enc, List.map_const', List.length_range,
    List.sum_replicate, smul_eq_mul]

section Complexity

variable {Z A : List Bool → List Bool} {L N Cc Rr : List Bool → ℕ}

/-- **The deleted code is computed in polynomial time.** -/
theorem deleteCodeS_FP (hz : Z ∈ FP) (hA : A ∈ FP) (hL : UnaryFn L) (hn : UnaryFn N)
    (hc : UnaryFn Cc) (hr : UnaryFn Rr) :
    (fun q => deleteCodeS F (Z q) (A q) (L q) (N q) (Cc q) (Rr q)) ∈ FP := by
  have hm := hn.sub (UnaryFn.const 1)
  have hmm := hm.mul hm
  have hz' := mem_FP_comp pairFst_mem_FP hz
  have hA' := mem_FP_comp pairFst_mem_FP hA
  have hrow := (UnaryFn.idx.mod hmm.lift).div hm.lift
  have hcol := (UnaryFn.idx.mod hmm.lift).mod hm.lift
  have hskip (hb : UnaryFn fun q : List Bool => Cc (pairFst q)) {I : List Bool → ℕ}
      (hI : UnaryFn I) : UnaryFn fun q => skipIdx (Cc (pairFst q)) (I q) :=
    UnaryFn.ite (FPPred.lt hI hb) hI (hI.add (UnaryFn.const 1))
  have hskip' (hb : UnaryFn fun q : List Bool => Rr (pairFst q)) {I : List Bool → ℕ}
      (hI : UnaryFn I) : UnaryFn fun q => skipIdx (Rr (pairFst q)) (I q) :=
    UnaryFn.ite (FPPred.lt hI hb) hI (hI.add (UnaryFn.const 1))
  exact flatMap_range_mem_FP' (hL.mul hmm) (fitTo_mem_FP (F.w_unary.comp hz')
    (affineCoefficientS_FP F hz' hA' hn.lift (UnaryFn.idx.div hmm.lift)
      (hskip hc.lift hrow) (hskip' hr.lift hcol)))

end Complexity

end Counting.OrderMin
