module

public import SchubertCounting.Paper.CountingProbePairCodeSolve
public import SchubertCounting.Paper.CountingFixedJoinPackedTables

/-!
# One iteration of the proof of Theorem 6.12 on windows

For a nonzero block of side `n = p q` the iteration of the proof of Theorem 6.12 starts from the
stored order `d` and the window of `6b` coefficients and performs:

* `π ↦ π²` (`FixedJoin.doubleCoeffWindow`, `12b` coefficients, `d ↦ 2d`);
* the update of the second list with `k = 12b` (`tblStepY`: `p²` updates with base size `h_Y`
  and passive size `1` on the `q × q` blocks `(i, j)`, `2k` coefficients of (8.37)), followed by
  the normalization `tblNorm` (Proposition 8.35: `e < k` the least exponent with a nonzero
  coefficient, `e = k` if there is none, `d' = d + e - 2b + ε₀`, keep `9b` coefficients from `e`
  on);
* the update of the first list with `k = 9b` (`tblStepX`: base size `h_X`, passive size `q`),
  followed by `tblNorm` keeping `6b` coefficients.

`tblIter` is this iteration; `tblSubS`, `tblStepYS`, `tblStepXS`, `tblNormS`, `tblIterS` are the
same operations on codes.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix FixedJoin

section Math

variable {K : Type} [Field K]

/-- The block `(i, j)` of side `q` of a window. -/
def tblSub (q : ℕ) {n k : ℕ} (W : Matrix (Fin n × Fin k) (Fin n) K) (i j : ℕ) :
    Matrix (Fin q × Fin k) (Fin q) K :=
  Matrix.of fun x c => tblAt W (i * q + x.1) x.2 (j * q + c)

/-- The least exponent `t < k` with a nonzero coefficient matrix, or `k` if there is none. -/
def tblLead {n k : ℕ} [DecidableEq K] (W : Matrix (Fin n × Fin k) (Fin n) K) : ℕ :=
  firstIdx (fun t => ¬ ∀ a < n, ∀ c < n, tblAt W a t c = 0) k

/-- The first `k₀` coefficients of a window. -/
def tblHead (k₀ : ℕ) {n k : ℕ} (W : Matrix (Fin n × Fin k) (Fin n) K) :
    Matrix (Fin n × Fin k₀) (Fin n) K :=
  dropCoeffWindow (M := k₀) 0 W

variable [DecidableEq K]

/-- **The update of the second list** (proof of Proposition 8.35, `Y`-case): the generic update
with base size `h_Y` and passive size `1` on each block `(i, j)` of side `q` of a window of side
`p q`, reassembled. -/
def tblStepY (hY b p q : ℕ) {m k : ℕ} (SY : Fin m → Matrix (Fin q) (Fin q) K) (ε : ℕ → Bool)
    (W : Matrix (Fin (p * q) × Fin k) (Fin (p * q)) K) :
    Matrix (Fin (p * q) × Fin (2 * k)) (Fin (p * q)) K :=
  Matrix.of fun x c =>
    tblAt (tblUpdate hY 1 b SY ε (tblSub q W (x.1 / q) (c / q))) (x.1 % q) x.2 (c % q)

/-- **The update of the first list** (proof of Proposition 8.35, `X`-case): the generic update
with base size `h_X` and passive size `q`. -/
def tblStepX (hX b q : ℕ) {m p k : ℕ} (SX : Fin m → Matrix (Fin p) (Fin p) K) (ε : ℕ → Bool)
    (W : Matrix (Fin (p * q) × Fin k) (Fin (p * q)) K) :
    Matrix (Fin (p * q) × Fin (2 * k)) (Fin (p * q)) K :=
  tblUpdate hX q b SX ε W

/-- **The normalization** at the end of the proof of Proposition 8.35: with `e` the least
exponent `e < k₀` of a nonzero coefficient (`e = k₀` if there is none), the new order
`d + e - 2b + ε₀` and the `M` coefficients from `e` on. -/
def tblNorm (b : ℕ) (c : Bool) (M k₀ : ℕ) {n k : ℕ} (d : ℤ)
    (W : Matrix (Fin n × Fin k) (Fin n) K) : ℤ × Matrix (Fin n × Fin M) (Fin n) K :=
  (d + tblLead (tblHead k₀ W) - 2 * b + c.toNat,
    dropCoeffWindow (M := M) (tblLead (tblHead k₀ W)) W)

/-- **One iteration** of the proof of Theorem 6.12: `π ↦ π²`, the second-list update with
`k = 12b` keeping `9b` coefficients, the first-list update with `k = 9b` keeping `6b`, with the
same `ε₀ = c` in both updates. -/
def tblIter (b : ℕ) (c : Bool) {n : ℕ}
    (stepY : Matrix (Fin n × Fin (2 * (6 * b))) (Fin n) K →
      Matrix (Fin n × Fin (2 * (2 * (6 * b)))) (Fin n) K)
    (stepX : Matrix (Fin n × Fin (9 * b)) (Fin n) K →
      Matrix (Fin n × Fin (2 * (9 * b))) (Fin n) K)
    (st : ℤ × Matrix (Fin n × Fin (6 * b)) (Fin n) K) :
    ℤ × Matrix (Fin n × Fin (6 * b)) (Fin n) K :=
  let st' := tblNorm b c (9 * b) (2 * (6 * b)) (2 * st.1) (stepY (doubleCoeffWindow st.2))
  tblNorm b c (6 * b) (9 * b) st'.1 (stepX st'.2)

end Math

section Code

variable (F : FieldCode)

/-- `tblSub` on codes. -/
def tblSubS (z X : List Bool) (q n k i j : ℕ) : List Bool :=
  tblEntriesS F z (q * k) q fun u c => tblAtS F z X n k (i * q + u / k) (u % k) (j * q + c)

/-- `tblStepY` on codes: the `p²` coded updates, then the reassembled window. -/
def tblStepYS (z X Y bits : List Bool) (m hY b p q k : ℕ) : List Bool :=
  let outs := (List.range (p * p)).flatMap fun ij =>
    tblUpdateS F z (tblSubS F z X q (p * q) k (ij / p) (ij % p)) Y bits (tblDims hY 1 b m q q k)
  tblEntriesS F z ((p * q) * (2 * k)) (p * q) fun u c =>
    tblAtS F z (blockOf (q * (2 * k) * q * F.w z) outs (u / (2 * k) / q * p + c / q)) q (2 * k)
      (u / (2 * k) % q) (u % (2 * k)) (c % q)

/-- `tblStepX` on codes. -/
def tblStepXS (z X Y bits : List Bool) (m hX b p q k : ℕ) : List Bool :=
  tblUpdateS F z X Y bits (tblDims hX q b m p (p * q) k)

/-- `tblNorm` on codes: the word of the new order (of the width of the word `A` of `d`) and the
coded window of `M` coefficients. -/
def tblNormS (z X A : List Bool) (n k k₀ M b : ℕ) (c : Bool) : List Bool :=
  let e := coeffWindowLeadS F z (dropCoeffWindowS F z X n n k k₀ 0) n n k₀
  wadd (wsub (wadd A (word A.length e)) (word A.length (2 * (b : ℤ)))) (word A.length c.toNat) ++
    dropCoeffWindowS F z X n n k M e

/-- `tblIter` on codes, from a state `word U d ++ window`. -/
def tblIterS (z SX SY bitsX bitsY state : List Bool) (mX mY hX hY b p q U : ℕ) (c : Bool) :
    List Bool :=
  let d := state.take U
  let W12 := doubleCoeffWindowS F z (state.drop U) (p * q) (p * q) (6 * b)
  let mid := tblNormS F z (tblStepYS F z W12 SY bitsY mY hY b p q (2 * (6 * b))) (wadd d d)
    (p * q) (2 * (2 * (6 * b))) (2 * (6 * b)) (9 * b) b c
  tblNormS F z (tblStepXS F z (mid.drop U) SX bitsX mX hX b p q (9 * b)) (mid.take U)
    (p * q) (2 * (9 * b)) (9 * b) (6 * b) b c

end Code

end Counting.ProbePair
