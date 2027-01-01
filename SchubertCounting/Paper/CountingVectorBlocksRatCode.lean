module

public import SchubertCounting.Paper.CountingAnchorBasisCode

/-!
# The code of the valuations `ν(q_1), …, ν(q_m)` (Corollary 6.13)

The vectors `ν(q_1), …, ν(q_m) ∈ ℚ^k` are given by their rational coordinates in binary: the
numerator and the denominator of every coordinate `ν(q_i)_j`, the vectors in order and the
coordinates of each in order. The code is read back with `AnchorBasis.codeWidth` and
`AnchorBasis.codeEntry`, as for a basis.

* `ratEntry ν l`: the numerator (`l` even) or the denominator (`l` odd) of the coordinate
  number `⌊l/2⌋ = ik + j`, that is, of `ν(q_i)_j`.
* `ratWidth ν`, `ratCode ν`: the width in unary, then the `2mk` integers as words.
* `codeEntry_ratCode`: reading the code back.
-/

@[expose] public section

namespace Counting.VectorBlocks

open Complexity LinearProgramming AnchorBasis

variable {m k : ℕ}

/-- The coordinate with number `x = ik + j`, that is, `ν(q_i)_j`. -/
def ratAt (ν : Fin m → Fin k → ℚ) (x : Fin (m * k)) : ℚ :=
  ν (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

/-- **The integers of the code of `ν`**: entry `2(ik + j)` is the numerator and entry
`2(ik + j) + 1` the denominator of `ν(q_i)_j` (zero past the end). -/
def ratEntry (ν : Fin m → Fin k → ℚ) (l : ℕ) : ℤ :=
  if h : l / 2 < m * k then
    if l % 2 = 0 then (ratAt ν ⟨l / 2, h⟩).num else (ratAt ν ⟨l / 2, h⟩).den
  else 0

/-- The number `ik + j` of the coordinate `ν(q_i)_j`. -/
theorem ratAt_idx (ν : Fin m → Fin k → ℚ) (i : Fin m) (j : Fin k) :
    ratAt ν ⟨i.val * k + j.val, by nlinarith [i.isLt, j.isLt]⟩ = ν i j := by
  have hx : (⟨i.val * k + j.val, by nlinarith [i.isLt, j.isLt]⟩ : Fin (m * k)) =
      finProdFinEquiv (i, j) := by
    ext
    simp only [finProdFinEquiv_apply_val]
    ring
  rw [ratAt, hx, Equiv.symm_apply_apply]

/-- The numerator of `ν(q_i)_j` in the code. -/
theorem ratEntry_num (ν : Fin m → Fin k → ℚ) (i : Fin m) (j : Fin k) :
    ratEntry ν (2 * (i.val * k + j.val)) = (ν i j).num := by
  have hl : i.val * k + j.val < m * k := by nlinarith [i.isLt, j.isLt]
  have h2 : 2 * (i.val * k + j.val) / 2 = i.val * k + j.val := by omega
  unfold ratEntry
  simp only [h2, hl, dite_true, Nat.mul_mod_right, ite_true]
  rw [ratAt_idx]

/-- The denominator of `ν(q_i)_j` in the code. -/
theorem ratEntry_den (ν : Fin m → Fin k → ℚ) (i : Fin m) (j : Fin k) :
    ratEntry ν (2 * (i.val * k + j.val) + 1) = (ν i j).den := by
  have hl : i.val * k + j.val < m * k := by nlinarith [i.isLt, j.isLt]
  have h2 : (2 * (i.val * k + j.val) + 1) / 2 = i.val * k + j.val := by omega
  have h3 : (2 * (i.val * k + j.val) + 1) % 2 = 1 := by omega
  unfold ratEntry
  simp only [h2, hl, dite_true, h3, one_ne_zero, ite_false]
  rw [ratAt_idx]

/-- Every coordinate number below `mk` is the number `ik + j` of a coordinate. -/
theorem exists_ratIdx {l : ℕ} (hl : l < m * k) :
    ∃ (i : Fin m) (j : Fin k), i.val * k + j.val = l := by
  refine ⟨(finProdFinEquiv.symm ⟨l, hl⟩).1, (finProdFinEquiv.symm ⟨l, hl⟩).2, ?_⟩
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨l, hl⟩ : Fin (m * k)))
  rw [finProdFinEquiv_apply_val] at h
  change _ = l at h
  linarith

/-- **The width of the code of `ν`**: one more than the largest binary length of a numerator
or denominator. -/
def ratWidth (ν : Fin m → Fin k → ℚ) : ℕ :=
  ((Finset.range (2 * (m * k))).sup fun l => (ratEntry ν l).natAbs.size) + 1

/-- **The code of `ν(q_1), …, ν(q_m)`**: the width `B` in unary, then the numerators and
denominators of the coordinates as words of width `B`. -/
def ratCode (ν : Fin m → Fin k → ℚ) : List Bool :=
  List.replicate (ratWidth ν) true ++ false ::
    (List.range (2 * (m * k))).flatMap fun l => word (ratWidth ν) (ratEntry ν l)

/-- The integers of the code fit its width. -/
theorem fits_ratEntry (ν : Fin m → Fin k → ℚ) {l : ℕ} (hl : l < 2 * (m * k)) :
    Fits (ratWidth ν) (ratEntry ν l) := by
  have hle : (ratEntry ν l).natAbs.size ≤ ratWidth ν - 1 := by
    unfold ratWidth
    rw [Nat.add_sub_cancel]
    exact Finset.le_sup (f := fun l => (ratEntry ν l).natAbs.size) (Finset.mem_range.2 hl)
  have hlt : (ratEntry ν l).natAbs < 2 ^ (ratEntry ν l).natAbs.size := Nat.lt_size_self _
  unfold Fits
  rw [Int.abs_eq_natAbs]
  calc ((ratEntry ν l).natAbs : ℤ) < (2 : ℤ) ^ (ratEntry ν l).natAbs.size := by
        exact_mod_cast hlt
    _ ≤ 2 ^ (ratWidth ν - 1) := pow_le_pow_right₀ (by norm_num) hle

private theorem takeWhile_replicate (B : ℕ) (l : List Bool) :
    (List.replicate B true ++ false :: l).takeWhile id = List.replicate B true := by
  induction B with
  | zero => rfl
  | succ B ih => simp [List.replicate_succ, ih]

/-- The width read from the code of `ν` is its width. -/
theorem codeWidth_ratCode (ν : Fin m → Fin k → ℚ) : codeWidth (ratCode ν) = ratWidth ν := by
  rw [codeWidth, ratCode, takeWhile_replicate, List.length_replicate]

/-- **Reading the code of `ν`**: the integer with number `l < 2mk` is `ratEntry ν l`. -/
theorem codeEntry_ratCode (ν : Fin m → Fin k → ℚ) {l : ℕ} (hl : l < 2 * (m * k)) :
    codeEntry (ratCode ν) l = ratEntry ν l := by
  have hd : (ratCode ν).drop (ratWidth ν + 1) =
      (List.range (2 * (m * k))).flatMap fun l => word (ratWidth ν) (ratEntry ν l) := by
    rw [ratCode, ← List.drop_drop, List.drop_left' (List.length_replicate ..)]
    rfl
  rw [codeEntry, codeWidth_ratCode, hd, blockOf_flatMap (fun _ => length_word _ _) _ _ hl,
    wordInt_word (fits_ratEntry ν hl)]

/-- The numerator of `ν(q_i)_j` read from the code. -/
theorem codeEntry_ratCode_num (ν : Fin m → Fin k → ℚ) (i : Fin m) (j : Fin k) :
    codeEntry (ratCode ν) (2 * (i.val * k + j.val)) = (ν i j).num := by
  have hl : i.val * k + j.val < m * k := by nlinarith [i.isLt, j.isLt]
  rw [codeEntry_ratCode ν (by omega), ratEntry_num]

/-- The denominator of `ν(q_i)_j` read from the code. -/
theorem codeEntry_ratCode_den (ν : Fin m → Fin k → ℚ) (i : Fin m) (j : Fin k) :
    codeEntry (ratCode ν) (2 * (i.val * k + j.val) + 1) = (ν i j).den := by
  have hl : i.val * k + j.val < m * k := by nlinarith [i.isLt, j.isLt]
  rw [codeEntry_ratCode ν (by omega), ratEntry_den]

end Counting.VectorBlocks
