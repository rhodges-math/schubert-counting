module

public import SchubertCounting.Paper.CountingProbePairCodeStep
public import SchubertCounting.Paper.CountingFixedJoinZeroPencilCode

/-!
# The start of the run of Theorem 6.12: `A_0(S_X, S_Y)` and its inverse

At `α = 0` the matrix `A_0(S_X, S_Y)` of (8.28) has entries in `K`:
`A_0 ⊗ Id_p ⊗ Id_q + ∑_i A_i ⊗ S_{X,i} ⊗ Id_q + ∑_j B_j ⊗ Id_p ⊗ S_{Y,j}`, with rows and columns
`((r, x), y)` (`r < t`, `x < p`, `y < q`) (`initMat`). The proof of Theorem 6.12 tests its
invertibility, inverts it by Gaussian elimination (`initInv`), and starts the run of a nonzero
block `(r, c)` of the inverse from the window with that block at `π^0` and zeros after
(`initWindow`); a zero block has minimum entry order `+∞`.

* `pairIdx`: the row-major enumeration `((r, x), y) ↦ (r p + x) q + y`.
* `initEntryS`, `initMatS`, `idMatS`, `initInvS`, `initInvertS`, `initWindowS`, `blockZeroS`:
  the same on codes.
-/

@[expose] public section

namespace Counting.ProbePair

open Complexity FPLinearAlgebra LinearProgramming Matrix FixedJoin

/-- The row-major enumeration `((r, x), y) ↦ (r p + x) q + y` of `[t] × [p] × [q]`. -/
def pairIdx (t p q : ℕ) : Fin (t * p * q) ≃ (Fin t × Fin p) × Fin q :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))

section Math

variable {K : Type} [Field K] {mF mG t p q : ℕ}

/-- **`A_0(S_X, S_Y)` over `K`**: `A_0 ⊗ Id ⊗ Id + ∑_i A_i ⊗ S_{X,i} ⊗ Id + ∑_j B_j ⊗ Id ⊗ S_{Y,j}`
with rows and columns `((r, x), y)`. -/
def initMat (C : Option (Fin mF ⊕ Fin mG) → Matrix (Fin t) (Fin t) K)
    (SX : Fin mF → Matrix (Fin p) (Fin p) K) (SY : Fin mG → Matrix (Fin q) (Fin q) K) :
    Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) K :=
  Matrix.of fun a b =>
    C none a.1.1 b.1.1 * (if a.1.2 = b.1.2 ∧ a.2 = b.2 then 1 else 0) +
      (∑ i, C (some (.inl i)) a.1.1 b.1.1 * SX i a.1.2 b.1.2 * (if a.2 = b.2 then 1 else 0)) +
      ∑ j, C (some (.inr j)) a.1.1 b.1.1 * (if a.1.2 = b.1.2 then 1 else 0) * SY j a.2 b.2

/-- The `(r, c)` block of a matrix with rows `((r, x), y)`, with rows and columns `(x, y)`. -/
def initBlock {R : Type*} (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) R)
    (r c : Fin t) : Matrix (Fin p × Fin q) (Fin p × Fin q) R :=
  fun x y => M ((r, x.1), x.2) ((c, y.1), y.2)

/-- **The initial window** of a block `B`: `B` at `π^0`, then `k - 1` zero coefficients. -/
def initWindow (B : Matrix (Fin p × Fin q) (Fin p × Fin q) K) (k : ℕ) :
    Matrix (Fin (p * q) × Fin k) (Fin (p * q)) K :=
  Matrix.of fun x c =>
    if x.2.val = 0 then B (finProdFinEquiv.symm x.1) (finProdFinEquiv.symm c) else 0

variable [DecidableEq K]

/-- **The computed inverse**: the column solves of `M X = Id` (free variables zero). -/
def initInv (M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) K) :
    Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) K :=
  congruenceReadMatrix (pairIdx t p q) (pairIdx t p q) (pairIdx t p q) (pairIdx t p q) M 1 1

/-- For an invertible matrix, the computed inverse is the inverse. -/
theorem initInv_eq {M : Matrix ((Fin t × Fin p) × Fin q) ((Fin t × Fin p) × Fin q) K}
    (hM : IsUnit M) : initInv M = Ring.inverse M := by
  refine congruenceReadMatrix_eq _ _ _ _ M 1 1 _ ⟨⟨Ring.inverse M, ?_⟩, fun X hX => ?_⟩
  · exact Ring.mul_inverse_cancel M hM
  · rw [Matrix.one_mul]
    calc X = Ring.inverse M * (M * X) := by
          rw [← Matrix.mul_assoc, Ring.inverse_mul_cancel M hM, Matrix.one_mul]
      _ = Ring.inverse M := by rw [hX, Matrix.mul_one]

omit [DecidableEq K] in
/-- A square matrix of full rank is invertible. -/
theorem isUnit_of_rank_eq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (h : M.rank = Fintype.card n) : IsUnit M := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  have htop : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [Matrix.finrank_range_mulVecLin, h, Module.finrank_fintype_fun_eq_card])
  intro v
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp htop v
  exact ⟨w, hw⟩

omit [DecidableEq K] in
/-- A square matrix is invertible exactly when it has full rank. -/
theorem isUnit_iff_rank_eq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) :
    IsUnit M ↔ M.rank = Fintype.card n :=
  ⟨fun h => Matrix.rank_of_isUnit M h, isUnit_of_rank_eq M⟩

end Math

section Code

variable (F : FieldCode)

/-- Entry `(u, v)` of the code of `A_0(S_X, S_Y)` (coefficients read from the code `A` of the
pencil, `S_X`, `S_Y` from their codes). -/
def initEntryS (z A SX SY : List Bool) (mF mG t p q u v : ℕ) : List Bool :=
  let r := u / q / p
  let x := u / q % p
  let y := u % q
  let r' := v / q / p
  let x' := v / q % p
  let y' := v % q
  F.addC z (F.addC z
    (F.mul z (affineCoefficientS F z A t 0 r r')
      (if x = x' ∧ y = y' then F.one z else F.zero z))
    (F.sumC z (fun i => F.mul z (F.mul z (affineCoefficientS F z A t (i + 1) r r')
      (FPNormRank.ryS F z SX p i x x')) (if y = y' then F.one z else F.zero z)) mF))
    (F.sumC z (fun j => F.mul z (F.mul z (affineCoefficientS F z A t (mF + 1 + j) r r')
      (if x = x' then F.one z else F.zero z)) (FPNormRank.ryS F z SY q j y y')) mG)

/-- The code of `A_0(S_X, S_Y)`. -/
def initMatS (z A SX SY : List Bool) (mF mG t p q : ℕ) : List Bool :=
  tblEntriesS F z (t * p * q) (t * p * q) (initEntryS F z A SX SY mF mG t p q)

/-- The code of the identity matrix of size `n`. -/
def idMatS (z : List Bool) (n : ℕ) : List Bool :=
  tblEntriesS F z n n fun a b => if a = b then F.one z else F.zero z

/-- The code of the computed inverse of a coded matrix of size `n`. -/
def initInvS (z M : List Bool) (n : ℕ) : List Bool :=
  congruenceReadS F z M (idMatS F z n) (idMatS F z n) n n n n

/-- The invertibility test: the coded matrix of size `n` has rank `n`. -/
def initInvertS (z M : List Bool) (n : ℕ) : Bool := decide (F.rankS z n n M = n)

/-- The code of the initial window with `k` coefficients of the block `(r, c)` of the coded
matrix `X` with rows `((r, x), y)`. -/
def initWindowS (z X : List Bool) (t p q k r c : ℕ) : List Bool :=
  tblEntriesS F z (p * q * k) (p * q) fun u c' =>
    if u % k = 0 then F.ent z X (t * p * q) (r * (p * q) + u / k) (c * (p * q) + c')
    else F.zero z

/-- The block `(r, c)` of the coded matrix `X` vanishes. -/
def blockZeroS (z X : List Bool) (t p q r c : ℕ) : Bool :=
  decide (coeffWindowLeadS F z (initWindowS F z X t p q 1 r c) (p * q) (p * q) 1 = 1)

end Code

end Counting.ProbePair
