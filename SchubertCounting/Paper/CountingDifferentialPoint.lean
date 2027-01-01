module

public import SchubertCounting.Paper.CountingTangentDual
public import SchubertCounting.Paper.CountingThirdFlag

/-!
# The points of the three charts and their tangent vectors

A point of the three charts over a commutative ring `R` (blocks `Mat_h(R)`) is `ChartPoint`: the
parameters `x, y, ζ` of the charts of `F, G, H`, the lower matrix `g`, the factorization (4.3)
`g = U P_{w₀} τ V`, and the equations of the pair (2.7) and of the third flag on representatives,
written with the products of the factors of Construction 2.22 (`chartMatrix a z x = X(x) P_z`):
`g · chartMatrix a' z y = chartMatrix a z x · b` and `chartMatrix a z x = U · chartMatrix a v ζ · c`
with `v = w₀ a'` and `b, c ∈ B⁺`.

The output list is `Q = (y^rev, τ, ζ^rev, x)` (`outList`, `ChartPoint.outBlocks`). A
tangent vector with target variation `δg` and right logarithmic variations `ξ` of the blocks of
`Q` is a point over the dual numbers lying over the given one (`IsTangentAt`).

`IsTangentAt.pair_eps` is the linearized equation of the pair: `δg gB + g δgB = δgA b + gA δb`,
where `δgA` is the chart differential `chartDiff` in the directions `ξ`.
-/

@[expose] public section

namespace Counting

open Matrix DualNumber BruhatIntervals BruhatIntervals.TypeA

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- The product of the factors of Construction 2.22 depends only on the parameters at its omissions.
-/
theorem factorProd_congr {Q : Type*} [Ring Q] (w : List (Fin (n - 1))) (ch : List Bool)
    {q q' : ℕ → Q} (hq : ∀ j, j < omitCount w ch → q j = q' j) :
    factorProd w ch q = factorProd w ch q' := by
  induction w generalizing ch q q' with
  | nil => rfl
  | cons i w ih =>
    cases ch with
    | nil => rfl
    | cons b ch =>
      cases b with
      | true => simp only [factorProd]; rw [ih ch hq]
      | false =>
        simp only [factorProd]
        rw [hq 0 (by simp [omitCount]), ih ch fun j hj => hq (j + 1) (by
          simp only [omitCount]; omega)]

/-- The number of omissions is the number of `false` choices. -/
theorem omitCount_eq (w : List (Fin (n - 1))) (ch : List Bool) (hl : ch.length = w.length) :
    omitCount w ch = ch.count false := by
  induction w generalizing ch with
  | nil => cases ch <;> simp_all [omitCount]
  | cons i w ih =>
    cases ch with
    | nil => simp at hl
    | cons b ch =>
      cases b <;> simp_all [omitCount]

/-- The chart of `(a, z)` has `paramCount a z` parameters. -/
theorem omitCount_chart (a z : Equiv.Perm (Fin n)) :
    omitCount (insertionWord a) (scanChoices a z) = paramCount a z :=
  omitCount_eq _ _ (length_scanChoices a z)

/-- **The points of the three charts**: the three charts, the pair (2.7), the factorization (4.3)
and the third flag, with invertible parameters. -/
structure ChartPoint (R : Type*) [CommRing R] (n h : ℕ) (a a' z : Equiv.Perm (Fin n)) where
  /-- The parameters of the chart of `F`. -/
  x : ℕ → Matrix (Fin h) (Fin h) R
  /-- The parameters of the chart of `G`. -/
  y : ℕ → Matrix (Fin h) (Fin h) R
  /-- The parameters of the chart of `H`. -/
  ζ : ℕ → Matrix (Fin h) (Fin h) R
  /-- The lower triangular matrix `g`. -/
  T : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)
  /-- The upper unitriangular factor `U` of (4.3). -/
  U : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)
  /-- The diagonal factor `τ` of (4.3). -/
  τ : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)
  /-- The upper unitriangular factor `V` of (4.3). -/
  V : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)
  /-- The upper triangular factor relating the representatives of `F = g G`. -/
  b : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)
  /-- The upper triangular factor relating the representatives of `F = U H`. -/
  c : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)
  unit_x : ∀ k, IsUnit (x k)
  unit_y : ∀ k, IsUnit (y k)
  unit_ζ : ∀ k, IsUnit (ζ k)
  lower : IsLowerTri T
  borel_b : InUpperBorel b
  pair : T * chartMatrix a' z y = chartMatrix a z x * b
  upper_U : IsUpperUni U
  diag_τ : IsDiagUnit τ
  upper_V : IsUpperUni V
  factor : T = U * permBlock Fin.revPerm * τ * V
  borel_c : InUpperBorel c
  third : chartMatrix a z x = U * chartMatrix a (Fin.revPerm * a') ζ * c

variable {a a' z : Equiv.Perm (Fin n)}

/-- The length `b` of the output list `Q`: `ℓ(u) + n + ℓ(v) + ℓ(z)` parameters. -/
abbrev outLen (n : ℕ) (a a' z : Equiv.Perm (Fin n)) : ℕ :=
  paramCount a' z + n + paramCount a (Fin.revPerm * a') + paramCount a z

/-- The ordered output list `Q = (y^rev, τ, ζ^rev, x)`, of length `dy + n + dz + dx`. -/
def outList {B : Type*} (dy dz dx : ℕ) (yb tb zb xb : ℕ → B) :
    Fin (dy + n + dz + dx) → B :=
  fun i => if i.val < dy then yb (dy - 1 - i.val)
    else if i.val < dy + n then tb (i.val - dy)
    else if i.val < dy + n + dz then zb (dy + n + dz - 1 - i.val)
    else xb (i.val - (dy + n + dz))

/-- The diagonal blocks of a block matrix as a list. -/
def diagBlocks (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)) :
    ℕ → Matrix (Fin h) (Fin h) R :=
  fun j => if hj : j < n then M ⟨j, hj⟩ ⟨j, hj⟩ else 1

/-- The blocks of the output list `Q` at a point. -/
def ChartPoint.outBlocks (p : ChartPoint R n h a a' z) :
    Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R :=
  outList (n := n) _ _ _ p.y (diagBlocks p.τ) p.ζ p.x

/-- The position of `x_k` in `Q`. -/
def xIdx (k : ℕ) (hk : k < paramCount a z) : Fin (outLen n a a' z) :=
  ⟨paramCount a' z + n + paramCount a (Fin.revPerm * a') + k, by unfold outLen; omega⟩

/-- The position of `y_k` in `Q` (reversed). -/
def yIdx (k : ℕ) (hk : k < paramCount a' z) : Fin (outLen n a a' z) :=
  ⟨paramCount a' z - 1 - k, by unfold outLen; omega⟩

/-- The position of `ζ_k` in `Q` (reversed). -/
def zIdx (k : ℕ) (hk : k < paramCount a (Fin.revPerm * a')) : Fin (outLen n a a' z) :=
  ⟨paramCount a' z + n + paramCount a (Fin.revPerm * a') - 1 - k, by unfold outLen; omega⟩

/-- The position of `τ_j` in `Q`. -/
def tIdx (j : ℕ) (hj : j < n) : Fin (outLen n a a' z) :=
  ⟨paramCount a' z + j, by unfold outLen; omega⟩

/-- Reading `x_k` from `Q`. -/
theorem outList_xIdx {B : Type*} (yb tb zb xb : ℕ → B) (k : ℕ) (hk : k < paramCount a z) :
    outList (n := n) _ _ _ yb tb zb xb (xIdx (a' := a') k hk) = xb k := by
  dsimp only [outList, xIdx]
  repeat' split
  all_goals first | (exfalso; omega) | (congr 1; omega)

/-- Reading `y_k` from `Q`. -/
theorem outList_yIdx {B : Type*} (yb tb zb xb : ℕ → B) (k : ℕ) (hk : k < paramCount a' z) :
    outList (n := n) _ _ _ yb tb zb xb (yIdx (a := a) k hk) = yb k := by
  dsimp only [outList, yIdx]
  repeat' split
  all_goals first | (exfalso; omega) | (congr 1; omega)

/-- Reading `ζ_k` from `Q`. -/
theorem outList_zIdx {B : Type*} (yb tb zb xb : ℕ → B) (k : ℕ)
    (hk : k < paramCount a (Fin.revPerm * a')) :
    outList (n := n) _ _ _ yb tb zb xb (zIdx (z := z) k hk) = zb k := by
  dsimp only [outList, zIdx]
  repeat' split
  all_goals first | (exfalso; omega) | (congr 1; omega)

/-- Reading `τ_j` from `Q`. -/
theorem outList_tIdx {B : Type*} (yb tb zb xb : ℕ → B) (j : ℕ) (hj : j < n) :
    outList (n := n) _ _ _ yb tb zb xb (tIdx (a := a) (a' := a') (z := z) j hj) = tb j := by
  dsimp only [outList, tIdx]
  repeat' split
  all_goals first | (exfalso; omega) | (congr 1; omega)

/-- A list of length `d` read as a sequence, extended by zero. -/
def extendZero {B : Type*} [Zero B] {d : ℕ} (ξ : Fin d → B) : ℕ → B :=
  fun k => if hk : k < d then ξ ⟨k, hk⟩ else 0

/-- The `x`-part of a list indexed by `Q`. -/
def outX {B : Type*} [Zero B] (ξ : Fin (outLen n a a' z) → B) : ℕ → B :=
  fun k => if hk : k < paramCount a z then ξ (xIdx k hk) else 0

/-- The `y`-part of a list indexed by `Q`. -/
def outY {B : Type*} [Zero B] (ξ : Fin (outLen n a a' z) → B) : ℕ → B :=
  fun k => if hk : k < paramCount a' z then ξ (yIdx k hk) else 0

/-- The `ζ`-part of a list indexed by `Q`. -/
def outZ {B : Type*} [Zero B] (ξ : Fin (outLen n a a' z) → B) : ℕ → B :=
  fun k => if hk : k < paramCount a (Fin.revPerm * a') then ξ (zIdx k hk) else 0

/-- `ξ` is the list of right logarithmic variations of the blocks of `Q` along a tangent
vector with target variation `δg`: a point over `R[ε]` lying over `p`, with `g + ε δg` and every
block `q` of `Q` moved to `(1 + ε ξ) q`. -/
def IsTangentAt (p : ChartPoint R n h a a' z)
    (δT : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (ξ : Fin (outLen n a a' z) → Matrix (Fin h) (Fin h) R) : Prop :=
  ∃ p' : ChartPoint (DualNumber R) n h a a' z,
    fstMat p'.T = p.T ∧ epsMat p'.T = δT ∧ fstMat p'.U = p.U ∧ fstMat p'.V = p.V ∧
    fstMat p'.τ = p.τ ∧ fstMat p'.b = p.b ∧ fstMat p'.c = p.c ∧
    ∀ i, p'.outBlocks i = (1 + (ε : DualNumber R) • liftBlk (ξ i)) * liftBlk (p.outBlocks i)

end Counting
