module

public import SchubertCounting.Paper.CountingVectorBlocksPack
public import SchubertCounting.Paper.CountingProbePairRunBlocks

/-!
# The procedure of Corollary 6.13

On the data `z` of Theorem 6.12 (the field `K`, `m_F`, `m_G` and `s` in unary), the code `A` of
a pencil of size `t ≤ s`, the code `V` of `ν(q_1), …, ν(q_m) ∈ ℚ^k` and `k`, the procedure

* takes `h = h_0 = h_X h_Y` of Theorem 6.12 (`vbH`), computed from `z` alone;
* computes `d_ν`, `R = 2 t h² R'`, `β = 2R + 1` and the exponents `a_i = enc(ν(q_i))`
  (`CountingVectorBlocksPack`), and writes them as words (`vbCX`, `vbCY`);
* runs the procedure of Theorem 6.12 with these exponents (`vbOrders`), on the probe tuples
  `S_X`, `S_Y` of the tuples `T_X`, `T_Y` of Construction 7.36 for the inputs of (8.27);
* decodes every returned finite order `o`: the `k` base-`β` digits of `o + (β^k - 1)/2`, minus
  `R`, are the numerators over `d_ν` of the coordinates of the minimum valuation.

The output is the invertibility bit, then the width `W` in unary, then for every block `(r, c)`
a finiteness flag followed by `d_ν` and the `k` numerators as words of width `W`.

* `vectorBlocksRaw`: the procedure.
* `blockValue`: reading the value of the block `(r, c)` from an output.
* `blockValue_vectorBlocksRaw`: the value read back is the stored flag and quotients.
-/

@[expose] public section

namespace Counting.VectorBlocks

open Complexity LinearProgramming AnchorBasis Finset VectorValuation ScalarBlocks FixedJoin

noncomputable section

/-! ### Reading an output -/

/-- The word width of an output, read from the run of ones after the first bit. -/
def outW (out : List Bool) : ℕ := codeWidth (out.drop 1)

/-- The stored value of the block `(r, c)` of an output for `t × t` blocks and `ℚ^k`. -/
def outBlock (t k : ℕ) (out : List Bool) (r c : ℕ) : List Bool :=
  blockOf (1 + outW out * (k + 1)) ((out.drop 1).drop (outW out + 1)) (r * t + c)

/-- **Reading a stored value**: `+∞` if the flag is unset, otherwise the vector of quotients
`n_j / d` of the stored integers `d, n_1, …, n_k`. -/
def readBlockValue (k W : ℕ) (x : List Bool) : WithTop (Lex (Fin k → ℚ)) :=
  if x[0]?.getD false = true then
    ↑(toLex fun j : Fin k =>
      (wordInt (blockOf W (x.drop 1) (j.val + 1)) : ℚ) / wordInt (blockOf W (x.drop 1) 0))
  else ⊤

/-- **The value of the block `(r, c)`** read from an output. -/
def blockValue (t k : ℕ) (out : List Bool) (r c : ℕ) : WithTop (Lex (Fin k → ℚ)) :=
  readBlockValue k (outW out) (outBlock t k out r c)

/-! ### The procedure -/

variable (B : FoldedFieldTable) {G R N : List Bool → ℕ}
  (hG : UnaryFn G) (hR : UnaryFn R) (hN : UnaryFn N)

/-- **The matrix size** `h = h_0 = h_X h_Y` of Theorem 6.12, computed from `K, m_F, m_G, s`
alone. -/
def vbH (z : List Bool) : ℕ := ProbePair.probePairH0 B hG hR hN z

/-- The number `n = mk` of coordinates of `ν(q_1), …, ν(q_m)`. -/
def vbCount (z : List Bool) (k : ℕ) : ℕ := (G z + R z) * k

/-- The degree bound `t h²`. -/
def vbDeg (z : List Bool) (t : ℕ) : ℕ := t * vbH B hG hR hN z * vbH B hG hR hN z

/-- The word width of the exponents. -/
def vbW (z V : List Bool) (t k : ℕ) : ℕ :=
  vbWidth V (vbCount (G := G) (R := R) z k) k (vbDeg B hG hR hN z t)

/-- **The exponent** `a_i = enc(ν(q_i))`. -/
def vbA (z V : List Bool) (t k i : ℕ) : ℤ :=
  vbExp V (vbCount (G := G) (R := R) z k) k (vbDeg B hG hR hN z t) i

/-- The exponents of the first list, as words. -/
def vbCX (z V : List Bool) (t k : ℕ) : List Bool :=
  (List.range (G z)).flatMap fun i => word (vbW B hG hR hN z V t k) (vbA B hG hR hN z V t k i)

/-- The exponents of the second list, as words. -/
def vbCY (z V : List Bool) (t k : ℕ) : List Bool :=
  (List.range (R z)).flatMap fun j =>
    word (vbW B hG hR hN z V t k) (vbA B hG hR hN z V t k (G z + j))

/-- **The answers of Theorem 6.12** at the exponents `a_i`. -/
def vbOrders (z A V : List Bool) (t k : ℕ) : List Bool :=
  ProbePair.probePairBlocksRawS B hG hR hN z A (vbCX B hG hR hN z V t k)
    (vbCY B hG hR hN z V t k) t (vbW B hG hR hN z V t k)

/-- The word width of the returned orders. -/
def vbOrderW (z V : List Bool) (t k : ℕ) : ℕ :=
  ProbePair.probePairWidth B hG hN z (vbW B hG hR hN z V t k)

/-- The word width of the output. -/
def vbOutW (z V : List Bool) (t k : ℕ) : ℕ :=
  vbOrderW B hG hR hN z V t k + vbW B hG hR hN z V t k

/-- The returned answer for the block `(r, c)`. -/
def vbAnswer (z A V : List Bool) (t k r c : ℕ) : List Bool :=
  blockAnswer (vbOrderW B hG hR hN z V t k) t (vbOrders B hG hR hN z A V t k) r c

/-- The returned order for the block `(r, c)`, when finite. -/
def vbOrderAt (z A V : List Bool) (t k r c : ℕ) : ℤ :=
  wordInt ((vbAnswer B hG hR hN z A V t k r c).drop 2)

/-- The finiteness flag of the returned order for the block `(r, c)`. -/
def vbFinite (z A V : List Bool) (t k r c : ℕ) : Bool :=
  (vbAnswer B hG hR hN z A V t k r c)[1]?.getD false

/-- The bound `R = 2 t h² R'`. -/
def vbR (z V : List Bool) (t k : ℕ) : ℤ :=
  2 * (vbDeg B hG hR hN z t : ℤ) * vbBound V (vbCount (G := G) (R := R) z k)

/-- The radix `β = 2R + 1`. -/
def vbBeta (z V : List Bool) (t k : ℕ) : ℤ :=
  vbRadix V (vbCount (G := G) (R := R) z k) (vbDeg B hG hR hN z t)

/-- The shift `(β^k - 1)/2 = Σ_{j<k} R β^{k-1-j}`. -/
def vbShift (β T : ℤ) (k : ℕ) : ℤ := ∑ j ∈ range k, T * β ^ (k - 1 - j)

/-- **The decoded integers of the block `(r, c)`**: `d_ν` (entry `0`), then the numerators
`d_ν γ_j`, the digit `k - j` of `o + (β^k - 1)/2` minus `R` (entry `j`). -/
def vbEntry (z A V : List Bool) (t k r c l : ℕ) : ℤ :=
  if l = 0 then vbDen V (vbCount (G := G) (R := R) z k) else
    VecVer.digW (vbOutW B hG hR hN z V t k) (vbBeta B hG hR hN z V t k)
        (vbOrderAt B hG hR hN z A V t k r c +
          vbShift (vbBeta B hG hR hN z V t k) (vbR B hG hR hN z V t k) k)
        (vbBeta B hG hR hN z V t k ^ (k - 1 - (l - 1))) -
      vbR B hG hR hN z V t k

/-- The stored value of the block number `q = rt + c`. -/
def vbBlockCode (z A V : List Bool) (t k q : ℕ) : List Bool :=
  vbFinite B hG hR hN z A V t k (q / t) (q % t) ::
    vecStr (vbOutW B hG hR hN z V t k) (vbEntry B hG hR hN z A V t k (q / t) (q % t)) (k + 1)

/-- **The procedure of Corollary 6.13**: the invertibility bit, the width in unary, then the
stored values of the `t²` blocks. -/
def vectorBlocksRaw (z A V : List Bool) (t k : ℕ) : List Bool :=
  (vbOrders B hG hR hN z A V t k)[0]?.getD false ::
    (List.replicate (vbOutW B hG hR hN z V t k) true ++ false ::
      (List.range (t * t)).flatMap (vbBlockCode B hG hR hN z A V t k))

/-! ### Reading the output back -/

private theorem takeWhile_replicate (W : ℕ) (l : List Bool) :
    (List.replicate W true ++ false :: l).takeWhile id = List.replicate W true := by
  induction W with
  | zero => rfl
  | succ W ih => simp [List.replicate_succ, ih]

/-- The stored value of a block has `1 + W (k + 1)` bits. -/
theorem length_vbBlockCode (z A V : List Bool) (t k q : ℕ) :
    (vbBlockCode B hG hR hN z A V t k q).length = 1 + vbOutW B hG hR hN z V t k * (k + 1) := by
  simp [vbBlockCode, length_vecStr]
  ring

/-- **Reading the value of the block `(r, c)`** of the output gives the stored flag and the
quotients of the stored integers. -/
theorem blockValue_vectorBlocksRaw (z A V : List Bool) {t : ℕ} (k : ℕ) (r c : Fin t) :
    blockValue t k (vectorBlocksRaw B hG hR hN z A V t k) r c =
      if vbFinite B hG hR hN z A V t k r c = true then
        ↑(toLex fun j : Fin k =>
          (wordInt (word (vbOutW B hG hR hN z V t k)
              (vbEntry B hG hR hN z A V t k r c (j.val + 1))) : ℚ) /
            wordInt (word (vbOutW B hG hR hN z V t k) (vbEntry B hG hR hN z A V t k r c 0)))
      else ⊤ := by
  set W := vbOutW B hG hR hN z V t k
  have hW : outW (vectorBlocksRaw B hG hR hN z A V t k) = W := by
    rw [outW, vectorBlocksRaw, List.drop_one, List.tail_cons, codeWidth, takeWhile_replicate,
      List.length_replicate]
  have hq : r.val * t + c.val < t * t := by nlinarith [r.isLt, c.isLt]
  have hdiv : (r.val * t + c.val) / t = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero fun h => by
      simpa [h] using r.isLt), Nat.div_eq_of_lt c.isLt, Nat.zero_add]
  have hmod : (r.val * t + c.val) % t = c.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  have hblk : outBlock t k (vectorBlocksRaw B hG hR hN z A V t k) r c =
      vbBlockCode B hG hR hN z A V t k (r.val * t + c.val) := by
    rw [outBlock, hW]
    have hd : ((vectorBlocksRaw B hG hR hN z A V t k).drop 1).drop (W + 1) =
        (List.range (t * t)).flatMap (vbBlockCode B hG hR hN z A V t k) := by
      rw [vectorBlocksRaw, List.drop_one, List.tail_cons, ← List.drop_drop,
        List.drop_left' (List.length_replicate ..)]
      rfl
    rw [hd, blockOf_flatMap (fun q => length_vbBlockCode B hG hR hN z A V t k q) _ _ hq]
  rw [blockValue, hblk, hW, readBlockValue, vbBlockCode, hdiv, hmod]
  simp only [List.getElem?_cons_zero, Option.getD_some, List.drop_one, List.tail_cons]
  congr 1
  refine congrArg _ (congrArg toLex (funext fun j => ?_))
  rw [blockOf_vecStr (by omega), blockOf_vecStr (by omega)]

end

end Counting.VectorBlocks
