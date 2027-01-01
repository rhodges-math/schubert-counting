module

public import SchubertCounting.Paper.CountingProbePairUpdateTrunc
public import SchubertCounting.Paper.CountingBitStep3Recover

/-! # The computation of Proposition 8.35 on truncated tables over `K`

A table `T : PTable K (Fin p × Fin q)` stores `d` and the coefficient matrices of
`π^{-d} A_α(S_X, S_Y)⁻¹_{r,c} mod π^k` (the matrix (8.36), with `k` the length of the list). The
rows and columns of a block are indexed by `(i, u) ∈ [p] × [q]`, in the order of the tensor
factors in (8.28). The computation uses only the table, the bits `ε` (with `ε_0 = ε none`), the
size bound `b`, the basis index `e` of Construction 8.12 and the probe tuple of the updated
list. It never uses the index sets `I, J` of (8.32).

* `probeReadK e F`: the readback (8.17) over `K`, the products `C A_i R` from the first block row
  of `F` (Lemma 8.16).
* **Update of `Y`** (`S = S_Y`, `q = (m_G + 2) h_Y`): for each `1 ≤ i, j ≤ p`, the block `(i, j)`
  of size `q` gives the congruence (8.24) of Proposition 8.23 at `S_Y` (`ySys`, `yRhs`) and the
  multiplier of (8.25) (`yRdo`). `yStepWith` takes one solution of the coefficient system of each
  congruence; `yAnswer` assembles the `p²` blocks of (8.37).
* **Update of `X`** (`S = S_X`, `p = (m_F + 2) h_X`): the `q × q` array of blocks of size `p`
  gives the products `C M_i R` as `h_X × h_X` arrays of blocks of size `q` (`xProd`, the
  readback with `Π ⊗ Id_q`), and one congruence (8.24) with an `h_X × h_X` array of blocks of
  size `pq` (`xSys`, `xRhs`, `xRdo`). `xStepWith` takes one solution of its coefficient system.
* Both steps end with `finishTable`: `e` is the least exponent of a nonzero coefficient of
  (8.37), the new order is `d' = d + e - 2b + ε_0`, and the new list has `k - 3b` coefficients.
* `someSol` chooses a solution of a coefficient system; every solution gives the same table.
-/

@[expose] public section

namespace Counting.ProbePair

open Matrix SkewFields FixedJoin BitStep Preserve

variable {K : Type} [Field K] {ι κ μ : Type*}

section Shift

/-- Coefficients of `π^{ε} X` from those of `X`, for a bit `ε`. -/
def bitShift (ε : Bool) (X : ℕ → Matrix ι κ K) (t : ℕ) : Matrix ι κ K :=
  if ε.toNat ≤ t then X (t - ε.toNat) else 0

end Shift

variable {m n p q : ℕ}

/-- **The readback (8.17) over `K`**: from the first block row of `F`, the matrices
`F_{0,0}`, `-F_{0,i}` and `F_{0,m+1} + E_{ee} F_{0,0}` (Lemma 8.16). -/
def probeReadK (e : Fin n) (F : Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K) :
    Option (Fin m) → Matrix (Fin n) (Fin n) K :=
  contractedCoeffs (probeBlk F 0 0) (fun i => probeBlk F 0 (probeCol i))
    (probeBlk F 0 (Fin.last (m + 1))) e

section Second

/-- Block `(i, j)` of size `q` of coefficient `t` of a table. -/
def yBlock (T : PTable K (Fin p × Fin q)) (i j : Fin p) (t : ℕ) : Matrix (Fin q) (Fin q) K :=
  Matrix.of fun u v => T.coeff t (i, u) (j, v)

/-- **The coefficient matrix of (8.24) at `S`** for one block `F` of size `q = (m + 2) n`:
`∑_l π^{ε_l} C B_l R ⊗ S_l`, with the products read from `F` by (8.17). -/
def ySys (S : Fin m → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K) (e : Fin n)
    (ε : Option (Fin m) → Bool) (F : ℕ → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K)
    (t : ℕ) : Matrix (Fin n × Fin ((m + 2) * n)) (Fin n × Fin ((m + 2) * n)) K :=
  rectTensor (fun l => bitShift (ε l) (fun t => probeReadK e (F t) l) t) (optLetter S)

/-- **The right-hand side of (8.24)**: `π^b (C η_c ⊗ Id_q)`, with `C η_c` column `e` of block
`(0, 0)` of `F`. -/
def yRhs (b : ℕ) (e : Fin n) (F : ℕ → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K)
    (t : ℕ) : Matrix (Fin n × Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K :=
  if b ≤ t then Matrix.of fun x c => if x.2 = c then probeBlk (F (t - b)) 0 0 x.1 e else 0
  else 0

/-- **The multiplier of (8.25)**: `π^b (η_r R ⊗ Id_q)`, with `η_r R` row `e` of block `(0, 0)`
of `F`. -/
def yRdo (b : ℕ) (e : Fin n) (F : ℕ → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K)
    (t : ℕ) : Matrix (Fin ((m + 2) * n)) (Fin n × Fin ((m + 2) * n)) K :=
  if b ≤ t then Matrix.of fun c x => if c = x.2 then probeBlk (F (t - b)) 0 0 e x.1 else 0
  else 0

/-- **The coefficients of (8.37) for the update of `Y`**: block `(i, j)` is
`∑_{l ≤ t} π^b (η_r R ⊗ Id_q)_{t-l} x_l` for the chosen solution `x` of block `(i, j)`. -/
def yAnswer (b : ℕ) (e : Fin n) (T : PTable K (Fin p × Fin ((m + 2) * n)))
    (sol : Fin p → Fin p → ℕ → Matrix (Fin n × Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K)
    (t : ℕ) : Matrix (Fin p × Fin ((m + 2) * n)) (Fin p × Fin ((m + 2) * n)) K :=
  Matrix.of fun x y => truncConv (yRdo b e (yBlock T x.1 y.1)) (sol x.1 y.1) t x.2 y.2

/-- `sol` solves the `p²` coefficient systems of the update of `Y` modulo `π^k`, `k` the length
of the table. -/
def YSolves (S : Fin m → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K) (e : Fin n)
    (b : ℕ) (ε : Option (Fin m) → Bool) (T : PTable K (Fin p × Fin ((m + 2) * n)))
    (sol : Fin p → Fin p → ℕ → Matrix (Fin n × Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K) :
    Prop :=
  ∀ i j, IsTruncSol T.coeffs.length (ySys S e ε (yBlock T i j)) (yRhs b e (yBlock T i j))
    (sol i j)

variable [DecidableEq K]

/-- **One update of the exponents of `Y`** (Proposition 8.35) from given solutions of the
coefficient systems: `d' = d + e - 2b + ε_0` and the `k - 3b` coefficients of (8.37) from the
least nonzero one. -/
def yStepWith (b : ℕ) (e : Fin n) (ε : Option (Fin m) → Bool)
    (T : PTable K (Fin p × Fin ((m + 2) * n)))
    (sol : Fin p → Fin p → ℕ → Matrix (Fin n × Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K) :
    PTable K (Fin p × Fin ((m + 2) * n)) :=
  finishTable (yAnswer b e T sol) T.coeffs.length b (T.ord + (ε none).toNat - 2 * b)

end Second

section First

/-- Block `(u, v)` of size `p` of coefficient `t` of a table (the array indexed by `[q]²`). -/
def xBlock (T : PTable K (Fin p × Fin q)) (u v : Fin q) (t : ℕ) : Matrix (Fin p) (Fin p) K :=
  Matrix.of fun x y => T.coeff t (x, u) (y, v)

/-- **The products `C M_l R` read with `Π ⊗ Id_q`**: the entry `((j, u), (l', v))` is entry
`(j, l')` of the readback (8.17) of block `(u, v)`. -/
def xProd (e : Fin n) (T : PTable K (Fin ((m + 2) * n) × Fin q)) (l : Option (Fin m))
    (t : ℕ) : Matrix (Fin n × Fin q) (Fin n × Fin q) K :=
  Matrix.of fun x y => probeReadK e (xBlock T x.2 y.2 t) l x.1 y.1

/-- **The coefficient matrix of (8.24) for the update of `X`**: `∑_l π^{ε_l} (C M_l R) ⊗ S_l`,
an `h_X × h_X` array of blocks of size `pq`. -/
def xSys (S : Fin m → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K) (e : Fin n)
    (ε : Option (Fin m) → Bool) (T : PTable K (Fin ((m + 2) * n) × Fin q)) (t : ℕ) :
    Matrix ((Fin n × Fin q) × Fin ((m + 2) * n)) ((Fin n × Fin q) × Fin ((m + 2) * n)) K :=
  rectTensor (fun l => bitShift (ε l) (xProd e T l) t) (optLetter S)

/-- **The right-hand side of (8.24) for the update of `X`**: `π^b (C (e_c ⊗ Id_q) ⊗ Id_p)`. -/
def xRhs (b : ℕ) (e : Fin n) (T : PTable K (Fin ((m + 2) * n) × Fin q)) (t : ℕ) :
    Matrix ((Fin n × Fin q) × Fin ((m + 2) * n)) (Fin q × Fin ((m + 2) * n)) K :=
  if b ≤ t then Matrix.of fun x y =>
    if x.2 = y.2 then probeBlk (xBlock T x.1.2 y.1 (t - b)) 0 0 x.1.1 e else 0
  else 0

/-- **The multiplier of (8.25) for the update of `X`**: `π^b ((e_r^T ⊗ Id_q) R ⊗ Id_p)`. -/
def xRdo (b : ℕ) (e : Fin n) (T : PTable K (Fin ((m + 2) * n) × Fin q)) (t : ℕ) :
    Matrix (Fin q × Fin ((m + 2) * n)) ((Fin n × Fin q) × Fin ((m + 2) * n)) K :=
  if b ≤ t then Matrix.of fun x y =>
    if x.2 = y.2 then probeBlk (xBlock T x.1 y.1.2 (t - b)) 0 0 e y.1.1 else 0
  else 0

/-- **The coefficients of (8.37) for the update of `X`**, reindexed from `[q] × [p]` to the
table order `[p] × [q]`. -/
def xAnswer (b : ℕ) (e : Fin n) (T : PTable K (Fin ((m + 2) * n) × Fin q))
    (sol : ℕ → Matrix ((Fin n × Fin q) × Fin ((m + 2) * n)) (Fin q × Fin ((m + 2) * n)) K)
    (t : ℕ) : Matrix (Fin ((m + 2) * n) × Fin q) (Fin ((m + 2) * n) × Fin q) K :=
  Matrix.of fun x y => truncConv (xRdo b e T) sol t (x.2, x.1) (y.2, y.1)

/-- `sol` solves the coefficient system of the update of `X` modulo `π^k`, `k` the length of
the table. -/
def XSolves (S : Fin m → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K) (e : Fin n)
    (b : ℕ) (ε : Option (Fin m) → Bool) (T : PTable K (Fin ((m + 2) * n) × Fin q))
    (sol : ℕ → Matrix ((Fin n × Fin q) × Fin ((m + 2) * n)) (Fin q × Fin ((m + 2) * n)) K) :
    Prop :=
  IsTruncSol T.coeffs.length (xSys S e ε T) (xRhs b e T) sol

variable [DecidableEq K]

/-- **One update of the exponents of `X`** (Proposition 8.35) from a given solution of the
coefficient system. -/
def xStepWith (b : ℕ) (e : Fin n) (ε : Option (Fin m) → Bool)
    (T : PTable K (Fin ((m + 2) * n) × Fin q))
    (sol : ℕ → Matrix ((Fin n × Fin q) × Fin ((m + 2) * n)) (Fin q × Fin ((m + 2) * n)) K) :
    PTable K (Fin ((m + 2) * n) × Fin q) :=
  finishTable (xAnswer b e T sol) T.coeffs.length b (T.ord + (ε none).toNat - 2 * b)

end First

section Chosen

/-- A solution of a coefficient system, when there is one. -/
noncomputable def someSol [Fintype κ] (k : ℕ) (S : ℕ → Matrix ι κ K) (r : ℕ → Matrix ι μ K) :
    ℕ → Matrix κ μ K :=
  open Classical in if h : ∃ x, IsTruncSol k S r x then Classical.choose h else 0

variable [DecidableEq K]

/-- **The update of `X`** with a chosen solution of the coefficient system. -/
noncomputable def xStep (S : Fin m → Matrix (Fin ((m + 2) * n)) (Fin ((m + 2) * n)) K)
    (e : Fin n) (b : ℕ) (ε : Option (Fin m) → Bool) (T : PTable K (Fin ((m + 2) * n) × Fin q)) :
    PTable K (Fin ((m + 2) * n) × Fin q) :=
  xStepWith b e ε T (someSol T.coeffs.length (xSys S e ε T) (xRhs b e T))

end Chosen

end Counting.ProbePair
