module

public import SchubertCounting.Paper.CountingFixedJoinWindowCode
public import SchubertCounting.Paper.CountingFPNormRankCode

/-!
# The update of one list on coefficient windows (Proposition 8.35, (8.27), (8.28))

A table `π^{-d} M mod π^k` of a block `M` of side `n` is stored as a window
`W : Matrix (Fin n × Fin k) (Fin n) K`: row `(a, t)` and column `c` hold the coefficient of
`π^t` in `π^{-d} M_{a,c}`. The update of the exponents of one list (proof of Proposition 8.35)
reads the products (bit-products) from the first block row of the table as in (8.20), forms the
congruence (8.27) for the probe tuple `S` (letters `m`, size `l = (m + 2) n_T`), with passive
blocks of size `g` (`g = q` for the first list, `g = 1` for the blocks of the second list),
equates the coefficients of `1, π, …, π^{k-1}`, solves the resulting linear system over `K` by
Gauss–Jordan elimination with free variables zero, and evaluates (8.28).

Indices: a window row or column is `o = x g + y` (`x < l`, `y < g`); a row of the congruence is
`R = (j g + y) l + x` (`j < n_T`), the order `((j, y), x)` of the coefficient systems of
Proposition 8.35; the flattened system has rows and columns `R k + t`. The readout keeps the
coefficients of `π^t` for `t < 2k`, enough for the normalization. The basis index of
Construction 8.12 is `e = 0`.

* `tblProd`: coefficient `t` of the products `C A_l R` (`l = 0` the constant coefficient).
* `tblSysCoeff`, `tblRhsCoeff`, `tblReadCoeff`: the coefficients of `π^u` of the matrix, the
  right-hand side of (8.27) and the matrix of (8.28).
* `tblUpdate`: the computed window of (8.28) (times `π^{2b}`, before normalization), with `2k`
  coefficients.
* `tblUpdateS`, `tblUpdateS_FP`: the computation on codes and its polynomial bound.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix FixedJoin

/-- **The dimensions of one update**: `letters` `m`, the side `large` `l` of the probe matrices,
the base size `small` `n_T`, the passive size `passive` `g`, the bound `budget` `b`, the window
side `side` `n` and the precision `precision` `k`. -/
structure UpdDims where
  /-- The number `m` of letters of the list. -/
  letters : ℕ
  /-- The side `l` of the probe matrices. -/
  large : ℕ
  /-- The size `n_T` of the underlying tuple. -/
  small : ℕ
  /-- The passive block size `g`. -/
  passive : ℕ
  /-- The bound `b`. -/
  budget : ℕ
  /-- The window side `n = l g`. -/
  side : ℕ
  /-- The precision `k`. -/
  precision : ℕ

namespace UpdDims

/-- The number `n_T n k` of rows and columns of the flattened system. -/
def rows (D : UpdDims) : ℕ := D.small * D.side * D.precision

/-- The probe index `x = R mod l` of a row `R` of the congruence. -/
def probeIdx (D : UpdDims) (R : ℕ) : ℕ := R % D.large

/-- The index `j g + y` of the products for a row `R = (j g + y) l + x` of the congruence. -/
def prodIdx (D : UpdDims) (R : ℕ) : ℕ := R / D.large

/-- All dimensions of a family of updates are polynomial-time unary numbers. -/
structure Unary (D : List Bool → UpdDims) : Prop where
  /-- Letters. -/
  letters : UnaryFn fun q => (D q).letters
  /-- Probe side. -/
  large : UnaryFn fun q => (D q).large
  /-- Base size. -/
  small : UnaryFn fun q => (D q).small
  /-- Passive size. -/
  passive : UnaryFn fun q => (D q).passive
  /-- Bound. -/
  budget : UnaryFn fun q => (D q).budget
  /-- Window side. -/
  side : UnaryFn fun q => (D q).side
  /-- Precision. -/
  precision : UnaryFn fun q => (D q).precision

/-- Unary dimensions stay unary after composition. -/
theorem Unary.comp {D : List Bool → UpdDims} (h : Unary D) {f : List Bool → List Bool}
    (hf : f ∈ FP) : Unary (D ∘ f) :=
  ⟨h.letters.comp hf, h.large.comp hf, h.small.comp hf, h.passive.comp hf, h.budget.comp hf,
    h.side.comp hf, h.precision.comp hf⟩

/-- The number of rows of the flattened system is unary. -/
theorem Unary.rows {D : List Bool → UpdDims} (h : Unary D) : UnaryFn fun q => (D q).rows :=
  (h.small.mul h.side).mul h.precision

/-- The probe index of a unary row is unary. -/
theorem Unary.probeIdx {D : List Bool → UpdDims} (h : Unary D) {R : List Bool → ℕ}
    (hR : UnaryFn R) : UnaryFn fun q => (D q).probeIdx (R q) :=
  hR.mod h.large

/-- The product index of a unary row is unary. -/
theorem Unary.prodIdx {D : List Bool → UpdDims} (h : Unary D) {R : List Bool → ℕ}
    (hR : UnaryFn R) : UnaryFn fun q => (D q).prodIdx (R q) :=
  hR.div h.large

end UpdDims

section Math

variable {K : Type} [Field K]

/-- **Entry `(a, t, c)` of a window**: the coefficient of `π^t` at `(a, c)`, zero out of
range. -/
def tblAt {n k : ℕ} (W : Matrix (Fin n × Fin k) (Fin n) K) (a t c : ℕ) : K :=
  if h : a < n ∧ t < k ∧ c < n then W (⟨a, h.1⟩, ⟨t, h.2.1⟩) ⟨c, h.2.2⟩ else 0

/-- **Coefficient `t` of the products** (bit-products), read from the first block row of the
table as in (8.20): for `l = 0`, `C A_0 R` is the last block plus `E_{ee} ⊗ Id_g` times the first
diagonal block; for `l = i + 1`, `C A_i R` is minus block `(0, l)`. Rows and columns
`a, c < n_T g`. -/
def tblProd (D : UpdDims) (w : ℕ → ℕ → ℕ → K) (l a c t : ℕ) : K :=
  if l = 0 then
    w a t ((D.letters + 1) * (D.small * D.passive) + c) + (if a < D.passive then w a t c else 0)
  else -w a t (l * (D.small * D.passive) + c)

/-- Entry `(x, x')` of `S_i`, with `S_0 = Id`. -/
def tblLetter (sx : ℕ → ℕ → ℕ → K) (i x x' : ℕ) : K :=
  if i = 0 then (if x = x' then 1 else 0) else sx (i - 1) x x'

/-- **The coefficient of `π^u` of the matrix of (8.27)**: block `(j, j')` is
`∑_i π^{ε_i} S_i ⊗ (C A_i R)_{j,j'}`. -/
def tblSysCoeff (D : UpdDims) (sx : ℕ → ℕ → ℕ → K) (ε : ℕ → Bool) (w : ℕ → ℕ → ℕ → K)
    (u R R' : ℕ) : K :=
  ∑ i ∈ Finset.range (D.letters + 1),
    if (ε i).toNat ≤ u then
      tblLetter sx i (D.probeIdx R) (D.probeIdx R') *
        tblProd D w i (D.prodIdx R) (D.prodIdx R') (u - (ε i).toNat)
    else 0

/-- **The coefficient of `π^u` of the right-hand side of (8.27)**: `π^b Id ⊗ (C e_c)_j`. -/
def tblRhsCoeff (D : UpdDims) (w : ℕ → ℕ → ℕ → K) (u R c : ℕ) : K :=
  if D.budget ≤ u ∧ D.probeIdx R = c / D.passive then
    w (D.prodIdx R) (u - D.budget) (c % D.passive)
  else 0

/-- **The coefficient of `π^u` of the matrix of (8.28)**: `π^b Id ⊗ (e_r^T R)_{j'}`. -/
def tblReadCoeff (D : UpdDims) (w : ℕ → ℕ → ℕ → K) (u o R' : ℕ) : K :=
  if D.budget ≤ u ∧ o / D.passive = D.probeIdx R' then
    w (o % D.passive) (u - D.budget) (D.prodIdx R')
  else 0

/-- Entry `(R k + t, R' k + t')` of the flattened system: `Sys_{t-t'}` for `t' ≤ t`. -/
def tblSys (D : UpdDims) (sx : ℕ → ℕ → ℕ → K) (ε : ℕ → Bool) (w : ℕ → ℕ → ℕ → K)
    (u v : ℕ) : K :=
  if v % D.precision ≤ u % D.precision then
    tblSysCoeff D sx ε w (u % D.precision - v % D.precision) (u / D.precision) (v / D.precision)
  else 0

/-- Entry `(R k + t, c)` of the flattened right-hand side: `Rhs_t`. -/
def tblRhs (D : UpdDims) (w : ℕ → ℕ → ℕ → K) (u c : ℕ) : K :=
  tblRhsCoeff D w (u % D.precision) (u / D.precision) c

/-- Entry `((o, t), R' k + t')` of the flattened readout: `Read_{t-t'}` for `t' ≤ t`. -/
def tblRead (D : UpdDims) (w : ℕ → ℕ → ℕ → K) (o t v : ℕ) : K :=
  if v % D.precision ≤ t then tblReadCoeff D w (t - v % D.precision) o (v / D.precision) else 0

/-- The dimensions of `tblUpdate`. -/
abbrev tblDims (nT g b m l n k : ℕ) : UpdDims := ⟨m, l, nT, g, b, n, k⟩

variable [DecidableEq K]

/-- **The update of one list on a window** (proof of Proposition 8.35): the flattened system of
(8.27) is solved column by column with free variables zero, and the readout (8.28) is
returned as a window with `2k` coefficients. -/
def tblUpdate (nT g b : ℕ) {m l n k : ℕ} (S : Fin m → Matrix (Fin l) (Fin l) K) (ε : ℕ → Bool)
    (W : Matrix (Fin n × Fin k) (Fin n) K) : Matrix (Fin n × Fin (2 * k)) (Fin n) K :=
  congruenceReadMatrix (Equiv.refl (Fin (tblDims nT g b m l n k).rows))
    (Equiv.refl (Fin (tblDims nT g b m l n k).rows)) finProdFinEquiv.symm (Equiv.refl (Fin n))
    (Matrix.of fun u v : Fin (tblDims nT g b m l n k).rows =>
      tblSys (tblDims nT g b m l n k) (FPNormRank.yAt S) ε (tblAt W) u v)
    (Matrix.of fun (u : Fin (tblDims nT g b m l n k).rows) (c : Fin n) =>
      tblRhs (tblDims nT g b m l n k) (tblAt W) u c)
    (Matrix.of fun (o : Fin n × Fin (2 * k)) (v : Fin (tblDims nT g b m l n k).rows) =>
      tblRead (tblDims nT g b m l n k) (tblAt W) o.1 o.2 v)

end Math

section Code

/-- Bit `i` of a list of bits, `false` past its end. -/
def bitAt (bits : List Bool) (i : ℕ) : Bool := bits[i]?.getD false

variable (F : FieldCode)

/-- Entry `(a, t, c)` of a coded window, `0` out of range. -/
def tblAtS (z X : List Bool) (n k a t c : ℕ) : List Bool :=
  if a < n ∧ t < k ∧ c < n then F.ent z X n (a * k + t) c else F.zero z

/-- Entry `(a, b)` of matrix `f` of a coded tuple, `0` out of range. -/
def tupAtS (z Y : List Bool) (m l f a b : ℕ) : List Bool :=
  if f < m ∧ a < l ∧ b < l then FPNormRank.ryS F z Y l f a b else F.zero z

/-- `tblProd` on codes. -/
def tblProdS (z X : List Bool) (D : UpdDims) (l a c t : ℕ) : List Bool :=
  if l = 0 then
    F.addC z (tblAtS F z X D.side D.precision a t ((D.letters + 1) * (D.small * D.passive) + c))
      (if a < D.passive then tblAtS F z X D.side D.precision a t c else F.zero z)
  else F.negC z (tblAtS F z X D.side D.precision a t (l * (D.small * D.passive) + c))

/-- `tblLetter` on codes. -/
def tblLetterS (z Y : List Bool) (D : UpdDims) (i x x' : ℕ) : List Bool :=
  if i = 0 then (if x = x' then F.one z else F.zero z)
  else tupAtS F z Y D.letters D.large (i - 1) x x'

/-- `tblSysCoeff` on codes. -/
def tblSysCoeffS (z X Y bits : List Bool) (D : UpdDims) (u R R' : ℕ) : List Bool :=
  F.sumC z (fun i =>
    if (bitAt bits i).toNat ≤ u then
      F.mul z (tblLetterS F z Y D i (D.probeIdx R) (D.probeIdx R'))
        (tblProdS F z X D i (D.prodIdx R) (D.prodIdx R') (u - (bitAt bits i).toNat))
    else F.zero z) (D.letters + 1)

/-- `tblRhsCoeff` on codes. -/
def tblRhsCoeffS (z X : List Bool) (D : UpdDims) (u R c : ℕ) : List Bool :=
  if D.budget ≤ u ∧ D.probeIdx R = c / D.passive then
    tblAtS F z X D.side D.precision (D.prodIdx R) (u - D.budget) (c % D.passive)
  else F.zero z

/-- `tblReadCoeff` on codes. -/
def tblReadCoeffS (z X : List Bool) (D : UpdDims) (u o R' : ℕ) : List Bool :=
  if D.budget ≤ u ∧ o / D.passive = D.probeIdx R' then
    tblAtS F z X D.side D.precision (o % D.passive) (u - D.budget) (D.prodIdx R')
  else F.zero z

/-- `tblSys` on codes. -/
def tblSysS (z X Y bits : List Bool) (D : UpdDims) (u v : ℕ) : List Bool :=
  if v % D.precision ≤ u % D.precision then
    tblSysCoeffS F z X Y bits D (u % D.precision - v % D.precision) (u / D.precision)
      (v / D.precision)
  else F.zero z

/-- `tblRhs` on codes. -/
def tblRhsS (z X : List Bool) (D : UpdDims) (u c : ℕ) : List Bool :=
  tblRhsCoeffS F z X D (u % D.precision) (u / D.precision) c

/-- `tblRead` on codes. -/
def tblReadS (z X : List Bool) (D : UpdDims) (o t v : ℕ) : List Bool :=
  if v % D.precision ≤ t then tblReadCoeffS F z X D (t - v % D.precision) o (v / D.precision)
  else F.zero z

/-- The row-major code of an `r × c` matrix given entry by entry, each entry fitted to the width
of the field codes. -/
def tblEntriesS (z : List Bool) (r c : ℕ) (entry : ℕ → ℕ → List Bool) : List Bool :=
  (List.range (r * c)).flatMap fun t => fitTo (F.w z) (entry (t / c) (t % c))

/-- **The update of one list on codes**: the coded system, right-hand side and readout, and the
coded column solver `FixedJoin.congruenceReadS`. -/
def tblUpdateS (z X Y bits : List Bool) (D : UpdDims) : List Bool :=
  congruenceReadS F z (tblEntriesS F z D.rows D.rows (tblSysS F z X Y bits D))
    (tblEntriesS F z D.rows D.side (tblRhsS F z X D))
    (tblEntriesS F z (D.side * (2 * D.precision)) D.rows
      (fun o v => tblReadS F z X D (o / (2 * D.precision)) (o % (2 * D.precision)) v))
    D.rows D.rows (D.side * (2 * D.precision)) D.side

end Code

end Counting.ProbePair
