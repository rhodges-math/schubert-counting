module

public import SchubertCounting.Ellipsoid.DyadicSize
public import SchubertCounting.Ellipsoid.WordStepEq
public import SchubertCounting.Ellipsoid.VecLoop

/-!
# The ellipsoid run on strings

An instance is read through `Ellipsoid.EllData`: the dimension `d`, the exponent `h` of the vertex
bound, the exponent `s` of the objective bound, the objective `cⱼ` (as words of width `s + 2`)
and the separation oracle `sep`, all functions of the input string `z`.

The state of the run is the integer vector of `ℓ = d² + 2d + 1` entries (matrix row by row,
centre, kept centre, the found flag as `0`/`1`) stored in words of width `W`
(`Ellipsoid.EllData.wid`). One round (`Ellipsoid.EllData.entry`) asks the oracle at the centre
with the query `pair (pair z 1^p) (centre)`; the answer is `pair flag (g)`, with `g` stored in
words of width `W`. The round then rebuilds every entry with the word operations of
`Ellipsoid.wNext`. Its entries depend only on the first `ℓ` entries of the old state
(`Ellipsoid.EllData.entry_congr`).

## Main definitions

* `Ellipsoid.EllData`, `Ellipsoid.EllData.query`, `Ellipsoid.EllData.entry`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming

/-- The data of an instance, as functions of the input string. -/
structure EllData where
  /-- The dimension `d`. -/
  dim : List Bool → ℕ
  /-- The exponent `h`: the vertex bound `(d m U²)^d` is at most `2^h`. -/
  hexp : List Bool → ℕ
  /-- The exponent `s`: the objective entries are at most `2^s`. -/
  sexp : List Bool → ℕ
  /-- The objective entry `cⱼ`. -/
  obj : List Bool → ℕ → ℤ
  /-- The separation oracle. -/
  sep : List Bool → List Bool

namespace EllData

variable (E : EllData)

/-- The precision `p`. -/
def pr (z : List Bool) : ℕ := prec (E.dim z) (E.hexp z) (E.sexp z)

/-- The size exponent `6p`. -/
def sz (z : List Bool) : ℕ := szExp (E.dim z) (E.hexp z) (E.sexp z)

/-- The word width of the run. -/
def wid (z : List Bool) : ℕ := 2 * E.sz z + 9 * E.pr z + E.sexp z + 8

/-- The number of bits of the square roots. -/
def bits (z : List Bool) : ℕ := E.sz z + 2 * E.pr z + 1

/-- The number `d² + 2d + 1` of entries of a state. -/
def len (z : List Bool) : ℕ := E.dim z * E.dim z + 2 * E.dim z + 1

/-- The number of rounds. -/
def steps (z : List Bool) : ℕ := runK (E.dim z) (E.hexp z) (E.sexp z)

/-- The objective entry read back at the width `W` (sign extension of its word of width
`s + 2`). -/
def cw (z : List Bool) (j : ℕ) : ℤ := wordInt (word (E.sexp z + 2) (E.obj z j))

/-- The base `T = 2 (2^h)² + 1` of the perturbation. -/
def tb (z : List Bool) : ℤ := 2 * ((2 ^ E.hexp z : ℕ) : ℤ) ^ 2 + 1

/-- The perturbed objective `T^d cⱼ + T^j`. -/
def lex (z : List Bool) (j : ℕ) : ℤ := E.tb z ^ E.dim z * E.cw z j + E.tb z ^ j

/-- The oracle query at the centre stored in `v`: `pair (pair z 1^p) (centre)`. -/
def query (z : List Bool) (v : ℕ → ℤ) : List Bool :=
  pair (pair z (List.replicate (E.pr z) true))
    (vecStr (E.wid z) (fun i => v (E.dim z * E.dim z + i)) (E.dim z))

/-- The oracle answer. -/
def ans (z : List Bool) (v : ℕ → ℤ) : List Bool := E.sep (E.query z v)

/-- The membership flag of the answer: the first bit of its first component. -/
def flag (z : List Bool) (v : ℕ → ℤ) : Bool := (pairFst (E.ans z v))[0]?.getD false

/-- The cut direction: `−c'` at members, the answer's vector otherwise. -/
def dir (z : List Bool) (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  if E.flag z v = true then -E.lex z j else rdW (E.wid z) (pairSnd (E.ans z v)) j

/-- Entry `i` of `M g`. -/
def mg (z : List Bool) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (E.dim z), v (i * E.dim z + j) * E.dir z v j

/-- The form `gᵀ M g`. -/
def sq (z : List Bool) (v : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range (E.dim z), E.dir z v i * E.mg z v i

/-- The found flag of the state. -/
def fnd (z : List Bool) (v : ℕ → ℤ) : Prop :=
  negW (E.wid z) (-v (E.dim z * E.dim z + 2 * E.dim z))

/-- The found flag is decidable. -/
instance (z : List Bool) (v : ℕ → ℤ) : Decidable (E.fnd z v) := by unfold fnd; infer_instance

/-- The centre beats the kept centre on the perturbed objective. -/
def better (z : List Bool) (v : ℕ → ℤ) : Prop :=
  negW (E.wid z) (∑ j ∈ Finset.range (E.dim z), E.lex z j * v (E.dim z * E.dim z + E.dim z + j) -
    ∑ j ∈ Finset.range (E.dim z), E.lex z j * v (E.dim z * E.dim z + j))

/-- The comparison of the centres is decidable. -/
instance (z : List Bool) (v : ℕ → ℤ) : Decidable (E.better z v) := by
  unfold better; infer_instance

/-- Entry `t` of the next state. -/
def entry (z : List Bool) (v : ℕ → ℤ) (t : ℕ) : ℤ :=
  if t < E.dim z * E.dim z then
    fdivW (E.wid z) (muNum (E.dim z) * (((E.dim z : ℤ) + 1) * E.sq z v * v t -
      2 * E.mg z v (t / E.dim z) * E.mg z v (t % E.dim z))) (muDen (E.dim z) * E.sq z v)
  else if t < E.dim z * E.dim z + E.dim z then
    v t - wShift (E.wid z) (E.bits z) (E.dim z) (E.mg z v (t - E.dim z * E.dim z)) (E.sq z v)
  else if t < E.dim z * E.dim z + 2 * E.dim z then
    (if E.flag z v = true ∧ (¬ E.fnd z v ∨ E.better z v) then v (t - E.dim z) else v t)
  else if E.fnd z v ∨ E.flag z v = true then 1 else 0

/-! ### Locality -/

variable {E}

/-- The query depends only on the stored entries. -/
theorem query_congr {z : List Bool} {v v' : ℕ → ℤ} (h : ∀ t < E.len z, v t = v' t) :
    E.query z v = E.query z v' := by
  unfold query
  rw [vecStr_congr fun i hi => h _ (by unfold len; omega)]

/-- Row-major positions of a square matrix are below `d²`. -/
theorem mul_add_lt {d i j : ℕ} (hi : i < d) (hj : j < d) : i * d + j < d * d := by
  have : (i + 1) * d ≤ d * d := Nat.mul_le_mul_right d hi
  nlinarith

/-- **The next state depends only on the first `ℓ` entries.** -/
theorem entry_congr (z : List Bool) (v v' : ℕ → ℤ) (h : ∀ t < E.len z, v t = v' t) :
    ∀ t < E.len z, E.entry z v t = E.entry z v' t := by
  have hq := query_congr h
  have hans : E.ans z v = E.ans z v' := by rw [ans, ans, hq]
  have hflag : E.flag z v = E.flag z v' := by rw [flag, flag, hans]
  have hdir : E.dir z v = E.dir z v' := by
    funext j; rw [dir, dir, hflag, hans]
  have hlen : E.dim z * E.dim z + 2 * E.dim z < E.len z := by unfold len; omega
  have hmg : ∀ i < E.dim z, E.mg z v i = E.mg z v' i := fun i hi => by
    unfold mg
    rw [hdir]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h _ (by have := mul_add_lt hi (Finset.mem_range.mp hj); omega)]
  have hsq : E.sq z v = E.sq z v' := by
    unfold sq
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hdir, hmg i (Finset.mem_range.mp hi)]
  have hfnd : E.fnd z v ↔ E.fnd z v' := by rw [fnd, fnd, h _ hlen]
  have hbet : E.better z v ↔ E.better z v' := by
    have e1 : ∑ j ∈ Finset.range (E.dim z), E.lex z j * v (E.dim z * E.dim z + E.dim z + j) =
        ∑ j ∈ Finset.range (E.dim z), E.lex z j * v' (E.dim z * E.dim z + E.dim z + j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [h _ (by have := Finset.mem_range.mp hj; omega)]
    have e2 : ∑ j ∈ Finset.range (E.dim z), E.lex z j * v (E.dim z * E.dim z + j) =
        ∑ j ∈ Finset.range (E.dim z), E.lex z j * v' (E.dim z * E.dim z + j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [h _ (by have := Finset.mem_range.mp hj; omega)]
    unfold better
    rw [e1, e2]
  intro t ht
  unfold entry
  by_cases h1 : t < E.dim z * E.dim z
  · have hd : 0 < E.dim z := by
      rcases Nat.eq_zero_or_pos (E.dim z) with h0 | h0
      · rw [h0] at h1; omega
      · exact h0
    have hdiv : t / E.dim z < E.dim z := (Nat.div_lt_iff_lt_mul hd).mpr h1
    simp only [h1, ↓reduceIte]
    rw [hsq, h t ht, hmg _ hdiv, hmg _ (Nat.mod_lt _ hd)]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t < E.dim z * E.dim z + E.dim z
    · simp only [h2, ↓reduceIte]
      rw [hsq, h t ht, hmg _ (by omega)]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : t < E.dim z * E.dim z + 2 * E.dim z
      · simp only [h3, ↓reduceIte, hflag, hfnd, hbet]
        rw [h t ht, h (t - E.dim z) (by omega)]
      · simp only [h3, ↓reduceIte, hflag, hfnd]

end EllData

end Ellipsoid
