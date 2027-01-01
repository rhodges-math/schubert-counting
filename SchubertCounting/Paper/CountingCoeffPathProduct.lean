module

public import SchubertCounting.Paper.CountingCoeffPathBidiag
public import SchubertCounting.Paper.CountingRankSecondTens

/-!
# Affine paths at a matrix point

A path consists of the starting and ending copy and a list of letters with matrix-unit indices
at the joins. Contracting a direction against two copy blocks inserts the corresponding
coefficient matrix between those blocks.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E F ι : Type*} [DivisionRing E] {n : ℕ}

/-- The block in copies `a, b` of a substituted matrix. -/
def copyBlock (A : Matrix (Fin n × ι) (Fin n × ι) E) (a b : ι) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => A (i, a) (j, b)

variable [Fintype ι] [DecidableEq ι]

/-- Restricting each copy index through a single matrix-unit direction. -/
theorem copyBlock_mul_direction (C : F → Matrix (Fin n) (Fin n) E)
    (A B : Matrix (Fin n × ι) (Fin n × ι) E) (e : F × ι × ι) (a b : ι) :
    copyBlock (A * dirMat C e * B) a b = copyBlock A a e.2.1 * C e.1 * copyBlock B e.2.2 b := by
  refine Matrix.ext fun i j => ?_
  let x : Fin n × ι → E := fun p => B p (j, b)
  change ((A * dirMat C e) *ᵥ x) (i, a) = _
  rw [← Matrix.mulVec_mulVec, dirMat_mulVec_eq, Matrix.mul_assoc]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, rkPlace, rkSlice,
    Matrix.mul_apply, x, copyBlock, Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_ite, Finset.sum_ite_eq']

omit [Fintype ι] [DecidableEq ι] in
/-- The ordered inverse-block product with coefficient matrices inserted at the path joins. -/
def affinePath (C : F → Matrix (Fin n) (Fin n) E) (A : Matrix (Fin n × ι) (Fin n × ι) E) :
    ι → List (F × ι × ι) → ι → Matrix (Fin n) (Fin n) E
  | a, [], b => copyBlock A a b
  | a, e :: es, b => copyBlock A a e.2.1 * C e.1 * affinePath C A e.2.2 es b

/-- The path product is the endpoint block of the lifted product on all copies. -/
theorem affinePath_eq_copyBlock (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (es : List (F × ι × ι)) (a b : ι) :
    affinePath C A a es b =
      copyBlock ((es.map fun e => A * dirMat C e).prod * A) a b := by
  induction es generalizing a with
  | nil => simp [affinePath]
  | cons e es ih =>
    simp only [affinePath, List.map_cons, List.prod_cons, mul_assoc (A * dirMat C e)]
    rw [copyBlock_mul_direction, ih]

/-- A direction at a path edge, extended by zero outside the path. -/
def pathDirection (C : F → Matrix (Fin n) (Fin n) E) (es : List (F × ι × ι)) (k : ℕ) :
    Matrix (Fin n × ι) (Fin n × ι) E :=
  (es[k]?).elim 0 (dirMat C)

private theorem pathProduct_succ_left {R : Type*} [Ring R] (B : ℕ → R) (i k : ℕ) :
    pathProduct B i (k + 1) = B i * pathProduct B (i + 1) k := by
  induction k with
  | zero => simp [pathProduct]
  | succ k ih =>
    change pathProduct B i (k + 1) * B (i + (k + 1)) =
      B i * (pathProduct B (i + 1) k * B (i + 1 + k))
    rw [ih, mul_assoc, show i + (k + 1) = i + 1 + k by omega]

private theorem pathProduct_shift {R : Type*} [Ring R] (B : ℕ → R) (i k : ℕ) :
    pathProduct B (i + 1) k = pathProduct (fun j => B (j + 1)) i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pathProduct B (i + 1) k * B (i + 1 + k) =
      pathProduct (fun j => B (j + 1)) i k * B (i + k + 1)
    rw [ih, show i + 1 + k = i + k + 1 by omega]

/-- The consecutive directions in the bidiagonal formula are the given path directions. -/
theorem pathProduct_directions (C : F → Matrix (Fin n) (Fin n) E)
    (A : Matrix (Fin n × ι) (Fin n × ι) E) (es : List (F × ι × ι)) :
    pathProduct (fun k => A * pathDirection C es k) 0 es.length =
      (es.map fun e => A * dirMat C e).prod := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.length_cons, pathProduct_succ_left, pathProduct_shift]
    have he : (fun k => A * pathDirection C (e :: es) (k + 1)) =
        (fun k => A * pathDirection C es k) := by
      funext k
      simp [pathDirection]
    rw [he, ih]
    simp [pathDirection]

end Counting
