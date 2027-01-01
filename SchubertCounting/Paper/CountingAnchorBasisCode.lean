module

public import SchubertCounting.Paper.CountingMembershipCode
public import SchubertCounting.Ellipsoid.WordSem

/-!
# The code of a basis of `ℚ^N`

A family `ω = (ω_p)_p` of vectors of `ℚ^N`, indexed by the lower positions, is given by its
rational coordinates in binary: the numerator and the denominator of every coordinate
`ω_{p,t}`, positions in the order of §2.3 and then coordinates in order.

* `basisEntry ω k`: the numerator (`k` even) or the denominator (`k` odd) of coordinate
  `⌊k/2⌋ mod N` of the position with number `⌊k/2⌋ / N`.
* `basisWidth ω`: one more than the largest binary length of these integers.
* `basisCode ω`: the width `B` in unary (`1^B 0`), then the `2N²` integers as words of width
  `B`.
* `AnchorBasis.codeWidth`, `AnchorBasis.codeEntry`: reading the width and the integers back;
  `codeEntry_basisCode` and `codeEntry_wordFn` show that this is correct and polynomial-time.
-/

@[expose] public section

namespace Counting

open Complexity LinearProgramming

variable {n : ℕ}

/-- The integers of the code of `ω`: entry `2(eN + t)` is the numerator and entry
`2(eN + t) + 1` the denominator of `ω_{e,t}`, for the position `e` with number `e` in the order of
§2.3 (zero past the end). -/
noncomputable def basisEntry (ω : LowerPos n → Fin (numLower n) → ℚ) (k : ℕ) : ℤ :=
  if h : k / 2 < numLower n * numLower n then
    if k % 2 = 0 then
      (ω ((posIdx n).symm ⟨k / 2 / numLower n, Nat.div_lt_of_lt_mul h⟩)
        ⟨k / 2 % numLower n, Nat.mod_lt _ (pos_of_lt_mul_self h)⟩).num
    else
      (ω ((posIdx n).symm ⟨k / 2 / numLower n, Nat.div_lt_of_lt_mul h⟩)
        ⟨k / 2 % numLower n, Nat.mod_lt _ (pos_of_lt_mul_self h)⟩).den
  else 0

/-- **The width of the code of `ω`**: one more than the largest binary length of a numerator
or denominator. -/
noncomputable def basisWidth (ω : LowerPos n → Fin (numLower n) → ℚ) : ℕ :=
  ((Finset.range (2 * (numLower n * numLower n))).sup fun k => (basisEntry ω k).natAbs.size) + 1

/-- **The code of a family `ω` of vectors of `ℚ^N`**: the width `B` in unary, then the
numerators and denominators of its coordinates as words of width `B`. -/
noncomputable def basisCode (ω : LowerPos n → Fin (numLower n) → ℚ) : List Bool :=
  List.replicate (basisWidth ω) true ++ false ::
    (List.range (2 * (numLower n * numLower n))).flatMap fun k =>
      word (basisWidth ω) (basisEntry ω k)

/-- The index of a coordinate `ω_{e,t}` in the code. -/
noncomputable def basisIdx (n : ℕ) (e : LowerPos n) (t : Fin (numLower n)) : ℕ :=
  (posIdx n e).val * numLower n + t.val

/-- The index of a coordinate is below `N²`. -/
theorem basisIdx_lt (e : LowerPos n) (t : Fin (numLower n)) :
    basisIdx n e t < numLower n * numLower n := by
  have h1 := (posIdx n e).isLt
  have h2 := t.isLt
  unfold basisIdx
  nlinarith

/-- The numerator of `ω_{e,t}` in the code. -/
theorem basisEntry_num (ω : LowerPos n → Fin (numLower n) → ℚ) (e : LowerPos n)
    (t : Fin (numLower n)) : basisEntry ω (2 * basisIdx n e t) = (ω e t).num := by
  have hN : 0 < numLower n := Nat.pos_of_ne_zero fun h => by simpa [h] using t.isLt
  have hk : 2 * basisIdx n e t / 2 = basisIdx n e t := by omega
  have hd : basisIdx n e t / numLower n = (posIdx n e).val := by
    unfold basisIdx
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
  have hm : basisIdx n e t % numLower n = t.val := by
    unfold basisIdx
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
  unfold basisEntry
  simp only [hk, basisIdx_lt e t, dite_true, Nat.mul_mod_right, ite_true]
  congr 2
  · exact (posIdx n).symm_apply_eq.2 (Fin.ext hd)
  · exact Fin.ext hm

/-- The denominator of `ω_{e,t}` in the code. -/
theorem basisEntry_den (ω : LowerPos n → Fin (numLower n) → ℚ) (e : LowerPos n)
    (t : Fin (numLower n)) : basisEntry ω (2 * basisIdx n e t + 1) = (ω e t).den := by
  have hN : 0 < numLower n := Nat.pos_of_ne_zero fun h => by simpa [h] using t.isLt
  have hk : (2 * basisIdx n e t + 1) / 2 = basisIdx n e t := by omega
  have h2 : (2 * basisIdx n e t + 1) % 2 = 1 := by omega
  have hd : basisIdx n e t / numLower n = (posIdx n e).val := by
    unfold basisIdx
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
  have hm : basisIdx n e t % numLower n = t.val := by
    unfold basisIdx
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
  unfold basisEntry
  simp only [hk, basisIdx_lt e t, dite_true, h2, one_ne_zero, ite_false]
  congr 3
  · exact (posIdx n).symm_apply_eq.2 (Fin.ext hd)
  · exact Fin.ext hm

/-- Every coordinate index of the code is the index of a coordinate `ω_{e,t}`. -/
theorem exists_basisIdx {k : ℕ} (hk : k < numLower n * numLower n) :
    ∃ e t, basisIdx n e t = k := by
  have hN := pos_of_lt_mul_self hk
  refine ⟨(posIdx n).symm ⟨k / numLower n, Nat.div_lt_of_lt_mul hk⟩,
    ⟨k % numLower n, Nat.mod_lt _ hN⟩, ?_⟩
  unfold basisIdx
  rw [OrderIso.apply_symm_apply]
  exact Nat.div_add_mod' k _

/-- The integers of the code fit its width. -/
theorem fits_basisEntry (ω : LowerPos n → Fin (numLower n) → ℚ) {k : ℕ}
    (hk : k < 2 * (numLower n * numLower n)) : Fits (basisWidth ω) (basisEntry ω k) := by
  have hle : (basisEntry ω k).natAbs.size ≤ basisWidth ω - 1 := by
    unfold basisWidth
    rw [Nat.add_sub_cancel]
    exact Finset.le_sup (f := fun k => (basisEntry ω k).natAbs.size) (Finset.mem_range.2 hk)
  have hlt : (basisEntry ω k).natAbs < 2 ^ (basisEntry ω k).natAbs.size := Nat.lt_size_self _
  unfold Fits
  rw [Int.abs_eq_natAbs]
  calc ((basisEntry ω k).natAbs : ℤ) < (2 : ℤ) ^ (basisEntry ω k).natAbs.size := by
        exact_mod_cast hlt
    _ ≤ 2 ^ (basisWidth ω - 1) := pow_le_pow_right₀ (by norm_num) hle

namespace AnchorBasis

/-- The width read from a code: the length of its leading run of `true`. -/
def codeWidth (b : List Bool) : ℕ := (b.takeWhile id).length

/-- The integer with number `k` read from a code. -/
def codeEntry (b : List Bool) (k : ℕ) : ℤ :=
  wordInt (blockOf (codeWidth b) (b.drop (codeWidth b + 1)) k)

private theorem takeWhile_replicate_true (B : ℕ) (l : List Bool) :
    (List.replicate B true ++ false :: l).takeWhile id = List.replicate B true := by
  induction B with
  | zero => rfl
  | succ B ih => simp [List.replicate_succ, ih]

/-- The width read from the code of `ω` is its width. -/
theorem codeWidth_basisCode (ω : LowerPos n → Fin (numLower n) → ℚ) :
    codeWidth (basisCode ω) = basisWidth ω := by
  rw [codeWidth, basisCode, takeWhile_replicate_true, List.length_replicate]

/-- **Reading the code of `ω`**: the integer with number `k < 2N²` is `basisEntry ω k`. -/
theorem codeEntry_basisCode (ω : LowerPos n → Fin (numLower n) → ℚ) {k : ℕ}
    (hk : k < 2 * (numLower n * numLower n)) :
    codeEntry (basisCode ω) k = basisEntry ω k := by
  have hd : (basisCode ω).drop (basisWidth ω + 1) =
      (List.range (2 * (numLower n * numLower n))).flatMap fun k =>
        word (basisWidth ω) (basisEntry ω k) := by
    rw [basisCode, ← List.drop_drop, List.drop_left' (List.length_replicate ..)]
    rfl
  rw [codeEntry, codeWidth_basisCode, hd, blockOf_flatMap (fun _ => length_word _ _) _ _ hk,
    wordInt_word (fits_basisEntry ω hk)]

variable {X : List Bool → List Bool} {W I : List Bool → ℕ}

/-- The width of a code is polynomial-time. -/
theorem codeWidth_unary (hX : X ∈ FP) : UnaryFn fun z => codeWidth (X z) :=
  UnaryFn.leadingTrueLength hX

/-- **The integers of a code are polynomial-time words** at every polynomial-time width that
holds the code width. -/
theorem codeEntry_wordFn (hW : UnaryFn W) (hX : X ∈ FP) (hI : UnaryFn I)
    (hle : ∀ z, codeWidth (X z) ≤ W z) : WordFn W fun z => codeEntry (X z) (I z) :=
  Ellipsoid.WordFn.wordInt hW (blockOf_mem_FP (codeWidth_unary hX)
    (drop_mem_FP hX ((codeWidth_unary hX).add (UnaryFn.const 1))) hI)
    fun z => by rw [length_blockOf]; exact hle z

end AnchorBasis

end Counting
