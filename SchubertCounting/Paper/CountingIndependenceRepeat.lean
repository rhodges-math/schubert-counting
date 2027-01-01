module

public import SchubertCounting.Paper.CountingIndependenceMap
public import SchubertCounting.Paper.CountingDifferentialSystem

/-!
# Repeating a scalar solution in blocks

A point of the three charts with blocks of size `1` (a scalar solution) is repeated in blocks of
size `h` by replacing every scalar `t` by `t I_h` (`ChartPoint.repeatBlk`): the map
`blkScalar h : t ↦ t I_h` is a ring homomorphism, so the equations of the charts persist. Block
matrices over `Mat_h` are read entrywise: the `(k, l)` entries of all blocks form a block matrix
with blocks of size `1` (`matEntry k l`), and a family of such matrices is assembled back
(`matOfEntries`). Taking `(k, l)` entries commutes with sums and with products by repeated
scalar matrices on either side (`matEntry_mul_scalar`, `matEntry_scalar_mul`), hence with the
chart differentials (`matEntry_chartDiff`). This is the bookkeeping behind "at a repeated
scalar solution the differential is tensored with the identity on `Mat_h`".
-/

@[expose] public section

namespace Counting

open Matrix

variable {R : Type*} [CommRing R] {n h : ℕ}

/-- **Repetition in blocks**: the ring homomorphism `Mat_1(R) → Mat_h(R)`, `t ↦ t I_h`. -/
noncomputable def blkScalar (h : ℕ) : Matrix (Fin 1) (Fin 1) R →+* Matrix (Fin h) (Fin h) R :=
  (Matrix.scalar (Fin h)).comp
    { toFun := fun M => M 0 0
      map_one' := by simp
      map_mul' := fun M N => by simp [Matrix.mul_apply]
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- The repeated scalar `t I_h`. -/
theorem blkScalar_apply (t : Matrix (Fin 1) (Fin 1) R) :
    blkScalar h t = Matrix.scalar (Fin h) (t 0 0) := rfl

/-- The `(k, l)` entry of a block, as a block of size `1`. -/
def blkEntry (k l : Fin h) : Matrix (Fin h) (Fin h) R →+ Matrix (Fin 1) (Fin 1) R where
  toFun X := Matrix.of fun _ _ => X k l
  map_zero' := by ext; simp
  map_add' X Y := by ext; simp

/-- The entries of `blkEntry`. -/
@[simp] theorem blkEntry_apply (k l : Fin h) (X : Matrix (Fin h) (Fin h) R) (i j : Fin 1) :
    blkEntry k l X i j = X k l := rfl

/-- The `(k, l)` entries of all blocks of a block matrix. -/
def matEntry (k l : Fin h) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) →+
      Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) R) :=
  (blkEntry k l).mapMatrix

/-- The blocks of `matEntry`. -/
@[simp] theorem matEntry_apply (k l : Fin h) (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (r c : Fin n) : matEntry k l M r c = blkEntry k l (M r c) := rfl

/-- Entries of a product with a repeated scalar on the right. -/
theorem blkEntry_mul_scalar (k l : Fin h) (X : Matrix (Fin h) (Fin h) R)
    (t : Matrix (Fin 1) (Fin 1) R) : blkEntry k l (X * blkScalar h t) = blkEntry k l X * t := by
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Matrix.mul_apply, Fin.sum_univ_one]
  simp [blkScalar_apply, Matrix.mul_diagonal]

/-- Entries of a product with a repeated scalar on the left. -/
theorem blkEntry_scalar_mul (k l : Fin h) (X : Matrix (Fin h) (Fin h) R)
    (t : Matrix (Fin 1) (Fin 1) R) : blkEntry k l (blkScalar h t * X) = t * blkEntry k l X := by
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Matrix.mul_apply, Fin.sum_univ_one]
  simp [blkScalar_apply, Matrix.diagonal_mul]

/-- **Entries of a product with a repeated block matrix on the right.** -/
theorem matEntry_mul_scalar (k l : Fin h) (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (A : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) R)) :
    matEntry k l (M * A.map (blkScalar h)) = matEntry k l M * A := by
  ext r c : 2
  simp only [matEntry_apply, Matrix.mul_apply, map_sum, Matrix.map_apply, blkEntry_mul_scalar]

/-- **Entries of a product with a repeated block matrix on the left.** -/
theorem matEntry_scalar_mul (k l : Fin h) (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R))
    (A : Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) R)) :
    matEntry k l (A.map (blkScalar h) * M) = A * matEntry k l M := by
  ext r c : 2
  simp only [matEntry_apply, Matrix.mul_apply, map_sum, Matrix.map_apply, blkEntry_scalar_mul]

/-- Entries of a block in one position. -/
theorem matEntry_single (k l : Fin h) (r c : Fin n) (X : Matrix (Fin h) (Fin h) R) :
    matEntry k l (Matrix.single r c X) = Matrix.single r c (blkEntry k l X) := by
  ext r' c' : 2
  simp only [matEntry_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- **The chart differentials at a repeated point, entrywise.** -/
theorem matEntry_chartDiff (k l : Fin h) (w : List (Fin (n - 1))) (ch : List Bool)
    (q : ℕ → Matrix (Fin 1) (Fin 1) R) (ξ : ℕ → Matrix (Fin h) (Fin h) R) :
    matEntry k l (chartDiff w ch (fun j => blkScalar h (q j)) ξ) =
      chartDiff w ch q fun j => blkEntry k l (ξ j) := by
  induction w generalizing ch q ξ with
  | nil => simp [chartDiff]
  | cons i w ih =>
    cases ch with
    | nil => simp [chartDiff]
    | cons b ch =>
      cases b with
      | true =>
        simp only [chartDiff]
        rw [← permBlock_map_hom (blkScalar h), matEntry_scalar_mul, ih]
      | false =>
        simp only [chartDiff, map_add]
        rw [← factorProd_map_hom (Q := Matrix (Fin 1) (Fin 1) R) (blkScalar h),
          matEntry_mul_scalar, matEntry_single, blkEntry_mul_scalar,
          ← shear_map (R := Matrix (Fin 1) (Fin 1) R) (blkScalar h), matEntry_scalar_mul, ih]

/-- Block matrices are determined by their entrywise block matrices. -/
theorem matEntry_ext {M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R)}
    (hMN : ∀ k l, matEntry k l M = matEntry k l N) : M = N := by
  ext r c k l
  exact congrFun (congrFun (congrFun (congrFun (hMN k l) r) c) 0) 0

/-- Blocks are determined by their entries. -/
theorem blkEntry_ext {X Y : Matrix (Fin h) (Fin h) R}
    (hXY : ∀ k l, blkEntry k l X = blkEntry k l Y) : X = Y := by
  ext k l
  exact congrFun (congrFun (hXY k l) 0) 0

/-- The block with entries `F k l`. -/
def blkOfEntries (F : Fin h → Fin h → Matrix (Fin 1) (Fin 1) R) : Matrix (Fin h) (Fin h) R :=
  Matrix.of fun k l => F k l 0 0

/-- The entries of the block assembled from entries. -/
theorem blkEntry_blkOfEntries (F : Fin h → Fin h → Matrix (Fin 1) (Fin 1) R) (k l : Fin h) :
    blkEntry k l (blkOfEntries F) = F k l := by
  ext i j
  simp [blkOfEntries, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]

/-- The block matrix with entrywise block matrices `F k l`. -/
def matOfEntries (F : Fin h → Fin h → Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) R)) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) R) :=
  Matrix.of fun r c => blkOfEntries fun k l => F k l r c

/-- The entrywise matrices of the assembled block matrix. -/
theorem matEntry_matOfEntries
    (F : Fin h → Fin h → Matrix (Fin n) (Fin n) (Matrix (Fin 1) (Fin 1) R)) (k l : Fin h) :
    matEntry k l (matOfEntries F) = F k l := by
  ext r c : 2
  simp only [matEntry_apply, matOfEntries, Matrix.of_apply, blkEntry_blkOfEntries]

/-- Zero blocks are zero entrywise. -/
theorem matOfEntries_apply_eq_zero {F : Fin h → Fin h → Matrix (Fin n) (Fin n)
    (Matrix (Fin 1) (Fin 1) R)} {r c : Fin n} (hF : ∀ k l, F k l r c = 0) :
    matOfEntries F r c = 0 := by
  ext k l
  simp [matOfEntries, blkOfEntries, hF k l]

variable {a a' z : Equiv.Perm (Fin n)}

/-- **A scalar solution repeated in blocks of size `h`**: every scalar `t` of a
point with blocks of size `1` is replaced by `t I_h`. -/
noncomputable def ChartPoint.repeatBlk (p : ChartPoint R n 1 a a' z) (h : ℕ) :
    ChartPoint R n h a a' z where
  x k := blkScalar h (p.x k)
  y k := blkScalar h (p.y k)
  ζ k := blkScalar h (p.ζ k)
  T := p.T.map (blkScalar h)
  U := p.U.map (blkScalar h)
  τ := p.τ.map (blkScalar h)
  V := p.V.map (blkScalar h)
  b := p.b.map (blkScalar h)
  c := p.c.map (blkScalar h)
  unit_x k := (p.unit_x k).map _
  unit_y k := (p.unit_y k).map _
  unit_ζ k := (p.unit_ζ k).map _
  lower := isLowerTri_map_hom _ p.lower
  borel_b := inUpperBorel_map_hom _ p.borel_b
  pair := by
    rw [← chartMatrix_map_hom, ← chartMatrix_map_hom, ← Matrix.map_mul, ← Matrix.map_mul, p.pair]
  upper_U := isUpperUni_map_hom _ p.upper_U
  diag_τ := isDiagUnit_map_hom _ p.diag_τ
  upper_V := isUpperUni_map_hom _ p.upper_V
  factor := by
    rw [p.factor, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, permBlock_map_hom]
  borel_c := inUpperBorel_map_hom _ p.borel_c
  third := by
    rw [← chartMatrix_map_hom, ← chartMatrix_map_hom, ← Matrix.map_mul, ← Matrix.map_mul,
      p.third]

end Counting
