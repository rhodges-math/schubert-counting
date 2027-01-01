module

public import SchubertCounting.Ellipsoid.WordSem
public import SchubertCounting.LinearProgramming.Vectors.Loop

/-!
# Integer square roots of words

The integer square root `⌊√n⌋` of `0 ≤ n < 4^B` is computed bit by bit from the top: round `j`
adds `2^{B−1−j}` to the partial root `r` if `(r + 2^{B−1−j})² ≤ n` (`Ellipsoid.sqrtStep`). After
`j` rounds `r = 2^{B−j} ⌊√n / 2^{B−j}⌋` (`Ellipsoid.sqrtLoop_inv`), so after `B` rounds `r = ⌊√n⌋`.

On words of width `W ≥ 2B + 4` the same loop is polynomial-time (`Ellipsoid.WordFn.sqrtW`) and
computes `⌊√n⌋` (`Ellipsoid.sqrtW_eq`).

## Main definitions

* `Ellipsoid.sqrtStep`, `Ellipsoid.sqrtStepStr`, `Ellipsoid.sqrtW`.

## Main results

* `Ellipsoid.sqrtLoop_eq`, `Ellipsoid.WordFn.sqrtW`, `Ellipsoid.sqrtW_eq`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming

/-- Round `j` of the square root of `n` with `B` bits: try the bit `2^{B−1−j}`. -/
def sqrtStep (n B j r : ℕ) : ℕ := if (r + 2 ^ (B - 1 - j)) ^ 2 ≤ n then r + 2 ^ (B - 1 - j) else r

/-- **The partial roots.** -/
theorem sqrtLoop_inv {n B : ℕ} (hn : n < 4 ^ B) :
    ∀ j ≤ B, loopN (sqrtStep n B) j 0 = 2 ^ (B - j) * (Nat.sqrt n / 2 ^ (B - j)) := by
  set s := Nat.sqrt n
  have hs : s < 2 ^ B := by
    rw [Nat.sqrt_lt', ← pow_mul, mul_comm, pow_mul]; exact hn
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.sub_zero, Nat.div_eq_of_lt hs]; rfl
  | succ j ih =>
    intro hj
    rw [loopN_succ, ih (by omega), sqrtStep]
    set e := B - 1 - j
    have he : B - j = e + 1 := by omega
    have he' : B - (j + 1) = e := by omega
    rw [he, he']
    set u := s / 2 ^ e
    have hu : s / 2 ^ (e + 1) = u / 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hu]
    have h1 : u * 2 ^ e ≤ s := Nat.div_mul_le_self s (2 ^ e)
    have h2 : s < 2 ^ e * (u + 1) := Nat.lt_mul_div_succ s (by positivity)
    have hc : 2 ^ (e + 1) * (u / 2) + 2 ^ e = 2 ^ e * (2 * (u / 2) + 1) := by ring
    have hr : 2 ^ (e + 1) * (u / 2) = 2 ^ e * (2 * (u / 2)) := by ring
    rw [hc, hr]
    simp only [← Nat.le_sqrt']
    rcases Nat.even_or_odd' u with ⟨w, hw | hw⟩
    · have hw2 : u / 2 = w := by omega
      rw [hw2]
      have : ¬ 2 ^ e * (2 * w + 1) ≤ s := by
        rw [hw] at h2; omega
      rw [hw]
      split_ifs with h
      · exact absurd h this
      · rfl
    · have hw2 : u / 2 = w := by omega
      rw [hw2]
      have : 2 ^ e * (2 * w + 1) ≤ s := by
        rw [hw] at h1; linarith
      rw [hw]
      split_ifs with h
      · rfl
      · exact absurd this h

/-- **The square root loop.** For `n < 4^B`, `B` rounds give `⌊√n⌋`. -/
theorem sqrtLoop_eq {n B : ℕ} (hn : n < 4 ^ B) : loopN (sqrtStep n B) B 0 = Nat.sqrt n := by
  rw [sqrtLoop_inv hn B le_rfl, Nat.sub_self, pow_zero, one_mul, Nat.div_one]

/-- Round `j` of the square root on words of width `W`: with the candidate
`c = r + 2^{B−1−j}`, keep `r` if `n − c²` is negative, else take `c`. -/
def sqrtStepStr (nw : List Bool) (W B j : ℕ) (r : List Bool) : List Bool :=
  Cobham.selectHead
    [msb (wsub nw (wmul (wadd r (wshl (word W 1) (B - 1 - j)))
      (wadd r (wshl (word W 1) (B - 1 - j)))))]
    r (wadd r (wshl (word W 1) (B - 1 - j)))

/-- The integer square root of `n` with `B` bits, computed on words of width `W`. -/
def sqrtW (W B : ℕ) (n : ℤ) : ℤ :=
  wordInt (loopN (fun j r => sqrtStepStr (word W n) W B j r) B (word W 0))

/-- A square-root round keeps the width. -/
theorem length_sqrtStepStr (nw : List Bool) (W B j : ℕ) {r : List Bool} (hr : r.length = W) :
    (sqrtStepStr nw W B j r).length = W := by
  have hc : (wadd r (wshl (word W 1) (B - 1 - j))).length = W := by
    rw [length_wadd _ _ (by rw [length_wshl, length_word, hr]), hr]
  unfold sqrtStepStr
  rw [selectHead_single]
  split_ifs
  · exact hr
  · exact hc

/-- The square-root loop keeps the width. -/
theorem length_sqrtLoop (W B : ℕ) (n : ℤ) :
    (loopN (fun j r => sqrtStepStr (word W n) W B j r) B (word W 0)).length = W :=
  length_loopN (fun j _ hr => length_sqrtStepStr _ W B j hr) (length_word W 0) B

/-- **The square root of words is polynomial-time**, for every radicand. -/
theorem WordFn.sqrtW {W B : List Bool → ℕ} {v : List Bool → ℤ} (hv : WordFn W v)
    (hB : UnaryFn B) : WordFn W fun z => Ellipsoid.sqrtW (W z) (B z) (v z) := by
  have hW := hv.width
  set ctx : List Bool → List Bool := fun q => pairFst (pairFst q)
  have hctx : ctx ∈ FP := ctx₂_mem_FP
  have hr : (fun q : List Bool => pairSnd (pairFst q)) ∈ FP :=
    mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hone : (fun q => word (W (ctx q)) 1) ∈ FP := (WordFn.const hW 1).comp hctx
  have hk : UnaryFn fun q => B (ctx q) - 1 - (pairSnd q).length :=
    ((hB.comp hctx).sub (UnaryFn.const 1)).sub UnaryFn.idx
  have hbit := wshl_mem_FP hone hk
  have hc := wadd_mem_FP hr hbit
  have hstep : (fun q => sqrtStepStr (word (W (ctx q)) (v (ctx q))) (W (ctx q)) (B (ctx q))
      (pairSnd q).length (pairSnd (pairFst q))) ∈ FP :=
    Cobham.selectHeadFn_mem_FP (msb_mem_FP (wsub_mem_FP (hv.comp hctx) (wmul_mem_FP hc hc)))
      hr hc
  have hloop := loopN_mem_FP (step := fun z j r => sqrtStepStr (word (W z) (v z)) (W z) (B z) j r)
    (init := fun z => word (W z) 0) (ℓ := W) hstep (WordFn.zero hW) hB hW
    (fun _ _ _ hr => length_sqrtStepStr _ _ _ _ hr) (fun _ => length_word _ _)
  exact mem_FP_of_eq hloop fun z => (word_wordInt (length_sqrtLoop _ _ _)).symm

/-- **Correctness of the square root of words.** For `0 ≤ n < 4^B` and `W ≥ 2B + 4`, the word
program computes `⌊√n⌋`. -/
theorem sqrtW_eq {W B : ℕ} {n : ℤ} (hn0 : 0 ≤ n) (hn : n < 4 ^ B) (hW : 2 * B + 4 ≤ W) :
    Ellipsoid.sqrtW W B n = (Nat.sqrt n.toNat : ℤ) := by
  set N := n.toNat
  have hN : (N : ℤ) = n := Int.toNat_of_nonneg hn0
  have hN4 : N < 4 ^ B := by have : (N : ℤ) < 4 ^ B := by rw [hN]; exact hn
                             exact_mod_cast this
  have hfit : ∀ a : ℤ, |a| < 4 ^ (B + 1) → Fits W a := fun a ha => by
    unfold Fits
    refine ha.trans_le ?_
    rw [show (4 : ℤ) ^ (B + 1) = 2 ^ (2 * B + 2) by
      rw [show 2 * B + 2 = 2 * (B + 1) by ring, pow_mul]; norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv := sqrtLoop_inv hN4
  have hs : Nat.sqrt N < 2 ^ B := by
    rw [Nat.sqrt_lt', ← pow_mul, mul_comm, pow_mul]; exact hN4
  have hrj : ∀ j ≤ B, loopN (sqrtStep N B) j 0 ≤ Nat.sqrt N := fun j hj => by
    rw [hinv j hj, mul_comm]; exact Nat.div_mul_le_self _ _
  have hsemi := loopN_semiconj (fun r : ℕ => word W (r : ℤ))
    (fun j r => sqrtStepStr (word W n) W B j r) (sqrtStep N B) 0 B (fun j hj => ?_)
  · rw [Ellipsoid.sqrtW]
    have h0 : word W (0 : ℤ) = word W ((0 : ℕ) : ℤ) := rfl
    rw [h0, hsemi, sqrtLoop_eq hN4]
    apply wordInt_word
    refine hfit _ ?_
    rw [abs_of_nonneg (by positivity)]
    have : ((Nat.sqrt N : ℕ) : ℤ) < 2 ^ B := by exact_mod_cast hs
    have : (2 : ℤ) ^ B ≤ 4 ^ (B + 1) := by
      calc (2 : ℤ) ^ B ≤ 4 ^ B := pow_le_pow_left₀ (by norm_num) (by norm_num) B
        _ ≤ 4 ^ (B + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  set r := loopN (sqrtStep N B) j 0
  have hr : r ≤ Nat.sqrt N := hrj j hj.le
  set k := B - 1 - j
  have hk : 2 ^ k ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcand : wadd (word W (r : ℤ)) (wshl (word W 1) k) = word W ((r + 2 ^ k : ℕ) : ℤ) := by
    rw [wshl_word, wadd_word]; push_cast; ring_nf
  have hc2 : ((r + 2 ^ k : ℕ) : ℤ) ^ 2 < 4 ^ (B + 1) := by
    have : r + 2 ^ k < 2 ^ (B + 1) := by rw [pow_succ]; omega
    have : ((r + 2 ^ k : ℕ) : ℤ) < 2 ^ (B + 1) := by exact_mod_cast this
    rw [show (4 : ℤ) ^ (B + 1) = (2 ^ (B + 1)) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
  have hdiff : Fits W (n - ((r + 2 ^ k : ℕ) : ℤ) * ((r + 2 ^ k : ℕ) : ℤ)) := by
    apply hfit
    rw [abs_lt]
    have h4 : (n : ℤ) < 4 ^ (B + 1) := hn.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    constructor <;> nlinarith [sq_nonneg (((r + 2 ^ k : ℕ) : ℤ))]
  simp only [sqrtStepStr]
  rw [hcand, wmul_word, wsub_word, msb_word hdiff, selectHead_single, sqrtStep]
  by_cases hle : (r + 2 ^ k) ^ 2 ≤ N
  · have : ¬ (n - ((r + 2 ^ k : ℕ) : ℤ) * ((r + 2 ^ k : ℕ) : ℤ) < 0) := by
      have : (((r + 2 ^ k) ^ 2 : ℕ) : ℤ) ≤ N := by exact_mod_cast hle
      rw [← hN]; push_cast at this ⊢; nlinarith
    have hk' : B - 1 - j = k := rfl
    simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, hk', hle]
  · have : n - ((r + 2 ^ k : ℕ) : ℤ) * ((r + 2 ^ k : ℕ) : ℤ) < 0 := by
      have : (N : ℤ) < (((r + 2 ^ k) ^ 2 : ℕ) : ℤ) := by exact_mod_cast not_le.mp hle
      rw [← hN]; push_cast at this ⊢; nlinarith
    have hk' : B - 1 - j = k := rfl
    simp only [this, decide_true, ↓reduceIte, hk', hle]

end Ellipsoid
