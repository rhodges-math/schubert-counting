module

public import SchubertCounting.Paper.CountingRankRoundMain
public import SchubertCounting.Paper.CountingLatticeFlat

/-! # Uniform actions on the copy index of a tensor pencil -/

@[expose] public section

namespace Counting

open Matrix

variable {R S : Type*} [Semiring R] [Semiring S]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a l : ℕ}

/-- A matrix acting on the copy index, identically in each coefficient block. -/
def foldedRepeatHom : Matrix ι ι R →+* Matrix (Fin a × ι) (Fin a × ι) R where
  toFun Z := flatMat (Matrix.scalar (Fin a) Z)
  map_zero' := by rw [map_zero]; rfl
  map_one' := by rw [map_one]; exact flatMatBlk_one
  map_add' Z W := by
    rw [map_add]
    rfl
  map_mul' Z W := by rw [map_mul, flatMatBlk_mul]

/-- Repeating a scalar on the copy index gives the same scalar on the entire tensor. -/
theorem foldedRepeat_scalar (z : R) :
    foldedRepeatHom (a := a) (Matrix.scalar ι z) = Matrix.scalar (Fin a × ι) z := by
  refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
  change (Matrix.scalar (Fin a) (Matrix.scalar ι z)) p q i j = _
  by_cases hp : p = q <;> by_cases hi : i = j <;>
    simp [hp, hi, Prod.ext_iff]

/-- Entrywise homomorphisms commute with the repeated action. -/
theorem foldedRepeat_map (φ : R →+* S) (Z : Matrix ι ι R) :
    (foldedRepeatHom (a := a) Z).map φ = foldedRepeatHom (Z.map φ) := by
  refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
  change φ ((Matrix.scalar (Fin a) Z) p q i j) = (Matrix.scalar (Fin a) (Z.map φ)) p q i j
  by_cases hp : p = q <;> simp [hp]

/-- The tensor sum written as a matrix of blocks in the copy index. -/
def foldedBlocks (A : Fin l → Matrix (Fin a) (Fin a) R) (Y : Fin l → Matrix ι ι R) :
    Matrix (Fin a) (Fin a) (Matrix ι ι R) :=
  Matrix.of fun p q => ∑ i, Matrix.scalar ι (A i p q) * Y i

variable {k : Type*} [Field k] {E : Type*} [DivisionRing E] [Algebra k E]

/-- Flattening the block tensor recovers the existing square tensor substitution. -/
theorem foldedBlocks_eq_tensMat (A : Fin l → Matrix (Fin a) (Fin a) E)
    (Y : Fin l → Matrix ι ι k) :
    flatMat (foldedBlocks A fun i => (Y i).map (algebraMap k E)) = tensMat A Y := by
  refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
  simp [flatMat, foldedBlocks, Matrix.sum_apply, tensMat]

/-- Right multiplication acts on each copy-index block. -/
theorem foldedBlocks_mul_right (A : Fin l → Matrix (Fin a) (Fin a) R)
    (Y : Fin l → Matrix ι ι R) (Z : Matrix ι ι R) :
    flatMat (foldedBlocks A Y) * foldedRepeatHom Z =
      flatMat (foldedBlocks A fun i => Y i * Z) := by
  have he : foldedBlocks A Y * Matrix.scalar (Fin a) Z =
      foldedBlocks A (fun i => Y i * Z) := by
    refine Matrix.ext fun p q => ?_
    simp [foldedBlocks, Matrix.mul_diagonal, Finset.sum_mul, mul_assoc]
  exact (flatMatBlk_mul _ _).symm.trans (congrArg flatMat he)

/-- Central left multiplication acts on each copy-index block. -/
theorem foldedBlocks_mul_left (A : Fin l → Matrix (Fin a) (Fin a) R)
    (Y : Fin l → Matrix ι ι R) (Z : Matrix ι ι R)
    (hZ : ∀ i j r, Commute (Z i j) r) :
    foldedRepeatHom Z * flatMat (foldedBlocks A Y) =
      flatMat (foldedBlocks A fun i => Z * Y i) := by
  have he : Matrix.scalar (Fin a) Z * foldedBlocks A Y =
      foldedBlocks A (fun i => Z * Y i) := by
    refine Matrix.ext fun p q => ?_
    simp only [Matrix.scalar_apply, Matrix.diagonal_mul, foldedBlocks, Matrix.of_apply,
      Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hComm : Commute (Matrix.scalar ι (A i p q)) Z :=
      Matrix.scalar_commute_iff.mpr (Matrix.ext fun u v => (hZ u v (A i p q)).symm.eq)
    have heq : Z * diagonal (fun _ : ι => A i p q) =
        diagonal (fun _ : ι => A i p q) * Z := hComm.eq.symm
    rw [heq]
  exact (flatMatBlk_mul _ _).symm.trans (congrArg flatMat he)

/-- Entrywise homomorphisms commute with the block tensor. -/
theorem foldedBlocks_map (φ : R →+* S) (A : Fin l → Matrix (Fin a) (Fin a) R)
    (Y : Fin l → Matrix ι ι R) :
    (flatMat (foldedBlocks A Y)).map φ =
      flatMat (foldedBlocks (fun i => (A i).map φ) (fun i => (Y i).map φ)) := by
  refine Matrix.ext fun ⟨p, i⟩ ⟨q, j⟩ => ?_
  simp [flatMat, foldedBlocks, Matrix.sum_apply, map_sum, map_mul]

end Counting
