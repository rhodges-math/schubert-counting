module

public import SchubertCounting.Ellipsoid.EllRunEq
public import SchubertCounting.Ellipsoid.StrEuclid

/-!
# Exact optimization with a separation oracle in polynomial time

The algorithm `Ellipsoid.EllData.ellOpt` runs the dyadic ellipsoid method on strings
(`Ellipsoid.EllData.run`) and then, for each coordinate of the kept centre, the selection of
convergents on strings. Its output is the vector of `2d` words of width
`Ellipsoid.EllData.wout`: the numerators, then the denominators, of the coordinates.

* `Ellipsoid.EllData.PolyTime.ellOpt`: if the instance data and the oracle are polynomial-time,
  so is `ellOpt` (no hypothesis on the oracle's answers).
* `Ellipsoid.EllData.SepSpec`: the strong separation oracles for a polyhedron
  `P = {x | C x ≤ b}`.

## Main definitions

* `Ellipsoid.EllData.SepSpec`, `Ellipsoid.EllData.ellOpt`.

## Main results

* `Ellipsoid.EllData.PolyTime.ellOpt`.
-/

@[expose] public section

namespace Ellipsoid

open Complexity LinearProgramming Matrix

namespace EllData

variable {E : EllData}

/-- The number `2p + 2` of steps of the selection of convergents. -/
def eN (E : EllData) (z : List Bool) : ℕ := 2 * E.pr z + 2

/-- The output word width. -/
def wout (E : EllData) (z : List Bool) : ℕ := 2 * ((E.sz z + 1) * E.eN z) + E.sz z + 4 + E.wid z

/-- Coordinate `j` of the kept centre stored in `x`. -/
def xj (E : EllData) (z x : List Bool) (j : ℕ) : ℤ :=
  rdW (E.wid z) x (E.dim z * E.dim z + E.dim z + j)

/-- The selection of convergents of coordinate `j` of the kept centre stored in `x`. -/
def eucl (E : EllData) (z x : List Bool) (j : ℕ) : List Bool :=
  selStr (E.wout z) (E.xj z x j) (2 ^ E.pr z) ((2 ^ E.hexp z : ℕ) : ℤ) (E.eN z)

/-- **The algorithm.** The numerators, then the denominators, of the coordinates of the kept
centre of the run, as `2d` words of width `wout`. -/
def ellOpt (E : EllData) (z : List Bool) : List Bool :=
  vecStr (E.wout z) (fun t => if t < E.dim z then rdW (E.wout z) (E.eucl z (E.run z) t) 6
    else rdW (E.wout z) (E.eucl z (E.run z) (t - E.dim z)) 7) (2 * E.dim z)

/-- The answer of the oracle to the query `pair (pair z 1^p) (x)`, `x` in words of width `W`. -/
def sepAns (E : EllData) (z : List Bool) (p W : ℕ) (x : Fin (E.dim z) → ℤ) : List Bool :=
  E.sep (pair (pair z (List.replicate p true)) (vecStr W (fget x) (E.dim z)))

/-- **Strong separation oracle for `P`** (Grötschel, Lovász and Schrijver (2.1.4)): asked at
`x/2^p` with `x` in words of width `W ≥ h + 2`, the answer is `pair flag (g)` with `g` in words
of width `W`; the first bit of `flag` says whether `x/2^p ∈ P`, and if not, `g ≠ 0`,
`|gⱼ| ≤ 2^h` and `g·y ≤ g·x/2^p` for all `y ∈ P`. -/
def SepSpec (E : EllData) (z : List Bool) (P : Set (Fin (E.dim z) → ℝ)) : Prop :=
  ∀ (p W : ℕ) (x : Fin (E.dim z) → ℤ), E.hexp z + 2 ≤ W → (∀ j, Fits W (x j)) →
    (((pairFst (E.sepAns z p W x))[0]?.getD false) = true ↔
      (fun i => (x i : ℝ) / 2 ^ p) ∈ P) ∧
    (((pairFst (E.sepAns z p W x))[0]?.getD false) = false →
      (fun j : Fin (E.dim z) => rdW W (pairSnd (E.sepAns z p W x)) j) ≠ 0 ∧
      (∀ j : Fin (E.dim z), |rdW W (pairSnd (E.sepAns z p W x)) j| ≤ 2 ^ E.hexp z) ∧
      ∀ y ∈ P, cvec (fun j : Fin (E.dim z) => rdW W (pairSnd (E.sepAns z p W x)) j) ⬝ᵥ y ≤
        cvec (fun j : Fin (E.dim z) => rdW W (pairSnd (E.sepAns z p W x)) j) ⬝ᵥ
          (fun i => (x i : ℝ) / 2 ^ p))

/-! ### Polynomial time -/

/-- **The algorithm is polynomial-time** whenever the instance data and the oracle are. -/
theorem PolyTime.ellOpt (P : E.PolyTime) : E.ellOpt ∈ FP := by
  have hZ := pairFst_mem_FP
  have hW := P.wid.comp hZ
  have hWo : UnaryFn fun y => E.wout (pairFst y) :=
    ((((((UnaryFn.const 2).mul ((P.sz.add (UnaryFn.const 1)).mul
      ((UnaryFn.const 2).mul P.pr |>.add (UnaryFn.const 2)))).add P.sz).add
      (UnaryFn.const 4)).add P.wid)).comp hZ
  have hd := P.dim.comp hZ
  have hrun : (fun y => E.run (pairFst y)) ∈ FP := comp_fst P.run
  have heucl : ∀ {J : List Bool → ℕ}, UnaryFn J →
      (fun y => E.eucl (pairFst y) (E.run (pairFst y)) (J y)) ∈ FP := fun {J} hJ => by
    have hX : WordFn (fun y => E.wout (pairFst y)) fun y =>
        E.xj (pairFst y) (E.run (pairFst y)) (J y) :=
      Ellipsoid.WordFn.wordInt hWo (blockOf_mem_FP hW hrun ((hd.mul hd).add hd |>.add hJ))
        fun y => by rw [length_blockOf]; unfold wout; omega
    have hY : WordFn (fun y => E.wout (pairFst y)) fun y => (2 : ℤ) ^ E.pr (pairFst y) :=
      ((WordFn.const hWo 1).mul_pow (P.pr.comp hZ)).of_eq fun y => one_mul _
    have hH : WordFn (fun y => E.wout (pairFst y)) fun y => ((2 ^ E.hexp (pairFst y) : ℕ) : ℤ) :=
      ((WordFn.const hWo 1).mul_pow (P.hexp.comp hZ)).of_eq fun y => by push_cast; ring
    exact selStr_mem_FP hX hY hH ((((UnaryFn.const 2).mul P.pr).add (UnaryFn.const 2)).comp hZ)
  refine vecStr_mem_FP (W := E.wout) (f := fun z t => if t < E.dim z then
    rdW (E.wout z) (E.eucl z (E.run z) t) 6
    else rdW (E.wout z) (E.eucl z (E.run z) (t - E.dim z)) 7)
    ((UnaryFn.const 2).mul P.dim) ?_
  exact WordFn.ite (FPPred.lt UnaryFn.idx hd)
    (Ellipsoid.WordFn.rdW hWo (heucl UnaryFn.idx) (UnaryFn.const 6))
    (Ellipsoid.WordFn.rdW hWo (heucl (UnaryFn.idx.sub hd)) (UnaryFn.const 7))

end EllData

end Ellipsoid
