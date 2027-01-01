module

public import SchubertCounting.Paper.CountingLatticeSquareDet

/-!
# Incidences, the letters `𝒰_f = H⁻¹ A_f` and the incidence square

For a column system `C`, the row blocks of `H` are the single anchor rows and the update blocks
(one per step); the variable blocks are the versions. An *incidence* is a pair `f = (e, v)` of a
row block and a variable block with nonzero block `A_f = r_e H p_v`; `A_f` is regarded as a
square matrix with zeros elsewhere (`incBlock`), and `H = ∑_f A_f` (`sum_incBlock`).

* `RowBlk`: row blocks; `rowBlk`: the block of a row; `IncIdx`: pairs (row block, version).
* `incBlock H f`: `A_f`; `IsIncidence H f`: `A_f ≠ 0`.
* **The letters** `letterU Hi H f = H⁻¹ A_f` (with `Hi` an inverse of `H`), `anchorVec Hi t j`
  `= H⁻¹ e_j t_j`, and `wordU Hi H w = 𝒰_{f_k} ⋯ 𝒰_{f_1}` for `w = f_1 ⋯ f_k`.
* **The incidence square** `incSquare H Y = ∑_f A_f ⊗ Y_f` for blocks over a commutative ring, as
  a matrix of size `s ℓ h` (`H` has `ℓ × ℓ` blocks, `Y_f ∈ Mat_h`); at `Y_f = I_h` it is `H ⊗ I_h`
  (`incSquare_one`).
-/

@[expose] public section

namespace Counting

open Matrix Finset

namespace ColSystem

variable {n G : ℕ} (C : ColSystem n G)

/-- Row blocks of `H`: a single anchor row, or the update block of a step. -/
abbrev RowBlk : Type := C.InitIdx ⊕ Fin G

/-- The row block of a row of `H`. -/
def rowBlk : C.InitIdx ⊕ C.NewIdx → C.RowBlk
  | .inl w => .inl w
  | .inr u => .inr u.1.1

/-- Candidate incidences: pairs of a row block and a variable block (a version). -/
abbrev IncIdx : Type := C.RowBlk × Ver n G

variable {Q : Type*} [Ring Q]

/-- **The block `A_f = r_e H p_v`** of the incidence `f = (e, v)`, as a square matrix with zeros
elsewhere. -/
def incBlock (H : Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) Q) (f : C.IncIdx) :
    Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) Q := fun r c =>
  if C.rowBlk r = f.1 ∧ C.verOf c = f.2 then H r c else 0

/-- `H` is the sum of its blocks. -/
theorem sum_incBlock (H : Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) Q) :
    ∑ f, C.incBlock H f = H := by
  classical
  ext r c
  rw [Matrix.sum_apply, Finset.sum_eq_single (C.rowBlk r, C.verOf c)]
  · simp [incBlock]
  · rintro ⟨e, v⟩ _ hne
    simp only [incBlock]
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hne (Prod.ext h1.symm h2.symm)
  · simp

/-- **The letter** `𝒰_f = H⁻¹ A_f`, for an inverse `Hi` of `H`. -/
def letterU (Hi H : Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) Q) (f : C.IncIdx) :
    Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) Q := Hi * C.incBlock H f

/-- **The word** `𝒰_w = 𝒰_{f_k} ⋯ 𝒰_{f_1}` for `w = f_1 ⋯ f_k` (the identity for the empty
word). -/
def wordU (Hi H : Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) Q) :
    List C.IncIdx → Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) Q
  | [] => 1
  | f :: w => wordU Hi H w * C.letterU Hi H f

/-- **The incidence square** `H(Y) = ∑_f A_f ⊗ Y_f` for `H` with `ℓ × ℓ` blocks over a
commutative ring `T` and `Y_f ∈ Mat_h(T)`, as a matrix indexed by (coordinate, first factor,
second factor). -/
def incSquare {T : Type*} [CommRing T] {ℓ h : ℕ}
    (H : Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) (Matrix (Fin ℓ) (Fin ℓ) T))
    (Y : C.IncIdx → Matrix (Fin h) (Fin h) T) :
    Matrix ((C.InitIdx ⊕ C.NewIdx) × Fin ℓ × Fin h) ((C.InitIdx ⊕ C.NewIdx) × Fin ℓ × Fin h) T :=
  fun p p' => ∑ f, C.incBlock H f p.1 p'.1 p.2.1 p'.2.1 * Y f p.2.2 p'.2.2

/-- At `Y_f = I_h` the incidence square is `H ⊗ I_h`. -/
theorem incSquare_one {T : Type*} [CommRing T] {ℓ h : ℕ}
    (H : Matrix (C.InitIdx ⊕ C.NewIdx) (C.InitIdx ⊕ C.NewIdx) (Matrix (Fin ℓ) (Fin ℓ) T))
    (p p' : (C.InitIdx ⊕ C.NewIdx) × Fin ℓ × Fin h) :
    C.incSquare H (fun _ => (1 : Matrix (Fin h) (Fin h) T)) p p' =
      H p.1 p'.1 p.2.1 p'.2.1 * (1 : Matrix (Fin h) (Fin h) T) p.2.2 p'.2.2 := by
  rw [incSquare, ← Finset.sum_mul]
  congr 1
  rw [← Matrix.sum_apply, ← Matrix.sum_apply, C.sum_incBlock]

end ColSystem

end Counting
