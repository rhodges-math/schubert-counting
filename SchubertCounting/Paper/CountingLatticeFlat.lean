module

public import SchubertCounting.Paper.CountingLatticeSquareDet
public import SchubertCounting.Paper.CountingLatticeFinite

/-!
# The square system with matrix blocks, flattened

The square `H`, the observation matrix `E` and the column versions of the square system make sense
over any ring `Q` (`ColSystem.sq`, `ColSystem.obs`, `ColSystem.solMat`). For `Q = Mat_ι(T)` over a
commutative ring `T` we flatten the blocks (`flatMat`) and obtain:
* `flatMatBlk_mul`, `flatMatBlk_one`: flattening is multiplicative;
* `det_flat_of_mul_fromRows`: elimination of a block of variables with unit determinant;
* `det_flat_updBlock`: the flattened update block has determinant `1` (block triangular in the
  step order with identity diagonal blocks);
* `det_flat_sq`: **`det H = det M_J`** for blocks (eliminating the update rows is triangular).
-/

@[expose] public section

namespace Counting

open Matrix Finset

section Flat

variable {l m n ι T : Type*}

/-- Flattening is multiplicative. -/
theorem flatMatBlk_mul [Fintype m] [Fintype ι] [NonUnitalNonAssocSemiring T]
    (A : Matrix l m (Matrix ι ι T)) (B : Matrix m n (Matrix ι ι T)) :
    flatMat (A * B) = flatMat A * flatMat B := by
  ext p q
  simp only [flatMat, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Flattening the identity gives the identity. -/
theorem flatMatBlk_one [DecidableEq m] [DecidableEq ι] [Zero T] [One T] :
    flatMat (1 : Matrix m m (Matrix ι ι T)) = 1 := by
  ext p q
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp [flatMat, Matrix.one_apply, Prod.ext_iff, h1, h2]

end Flat

section Elim

variable {α β ι T : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β]
  [DecidableEq ι] [CommRing T]

/-- **Elimination of a block of variables, with matrix blocks**: if `H [I; Ψ] = [M; 0]` and the
flattened block `H₂₂` has determinant `1`, then `det H = det M` after flattening. -/
theorem det_flat_of_mul_fromRows (H : Matrix (α ⊕ β) (α ⊕ β) (Matrix ι ι T))
    (Ψ : Matrix β α (Matrix ι ι T)) (M : Matrix α α (Matrix ι ι T))
    (h : H * fromRows 1 Ψ = fromRows M 0) (hD : (flatMat H.toBlocks₂₂).det = 1) :
    (flatMat H).det = (flatMat M).det := by
  set e := Equiv.sumProdDistrib α β ι
  have h1 : fromRows (1 : Matrix (α × ι) (α × ι) T) (flatMat Ψ) =
      (flatMat (fromRows 1 Ψ)).submatrix e.symm id := by
    ext x q
    rcases x with ⟨a, i⟩ | ⟨b, i⟩
    · by_cases h1 : a = q.1 <;> by_cases h2 : i = q.2 <;>
        simp [e, flatMat, Prod.ext_iff, h1, h2]
    · rfl
  have h2 : fromRows (flatMat M) (0 : Matrix (β × ι) (α × ι) T) =
      (flatMat (fromRows M 0)).submatrix e.symm id := by
    ext x q
    rcases x with ⟨a, i⟩ | ⟨b, i⟩ <;> rfl
  have key : (flatMat H).submatrix e.symm e.symm * fromRows 1 (flatMat Ψ) =
      fromRows (flatMat M) 0 := by
    rw [h1, h2, submatrix_mul_equiv _ _ _ e.symm, ← flatMatBlk_mul, h]
  have hD' : ((flatMat H).submatrix e.symm e.symm).toBlocks₂₂.det = 1 := by
    rw [← hD]; rfl
  rw [← ColSystem.det_of_mul_fromRows _ _ _ key hD', det_submatrix_equiv_self]

end Elim

namespace ColSystem

variable {n G : ℕ} (C : ColSystem n G) {ι T : Type*} [Fintype ι] [DecidableEq ι] [CommRing T]

/-- **The flattened update block has determinant `1`.** -/
theorem det_flat_updBlock (X : Matrix (Fin n) (Fin n) (Matrix ι ι T))
    (y : Fin G → Matrix ι ι T) (jr jc : C.InitIdx → Fin n) :
    (flatMat (C.updBlock X y jr jc)).det = 1 := by
  classical
  have hT : (flatMat (C.updBlock X y jr jc)).BlockTriangular
      fun p => OrderDual.toDual p.1.1.1 := by
    intro p p' h
    have hne : p.1 ≠ p'.1 := fun e => by simp [e] at h
    simp only [flatMat]
    rw [C.updBlock_of_le X y jr jc (le_of_lt h), ite_eq_right hne, Matrix.zero_apply]
  rw [hT.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have h1 : (flatMat (C.updBlock X y jr jc)).toSquareBlock (fun p => OrderDual.toDual p.1.1.1)
      a = 1 := by
    ext ⟨p, hp⟩ ⟨p', hp'⟩
    simp only [Matrix.toBlock_apply, flatMat, Matrix.one_apply, Subtype.mk.injEq]
    rw [C.updBlock_of_le X y jr jc
      (le_of_eq (OrderDual.toDual.injective (hp.trans hp'.symm)))]
    by_cases h : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;>
      simp [h, h2, Matrix.one_apply, Prod.ext_iff]
  rw [h1, det_one]

/-- **`Δ = det H = det M_J` with matrix blocks** (flattened). -/
theorem det_flat_sq (X : Matrix (Fin n) (Fin n) (Matrix ι ι T)) (y : Fin G → Matrix ι ι T)
    (jr jc : C.InitIdx → Fin n) :
    (flatMat (C.sq X y jr jc)).det = (flatMat (C.anchorSq X y jr jc)).det := by
  classical
  refine det_flat_of_mul_fromRows _ (C.solNew y) _ ?_ (C.det_flat_updBlock X y jr jc)
  rw [← C.solMat_eq_fromRows]
  exact C.sq_mul_solMat X y jr jc

end ColSystem

end Counting
