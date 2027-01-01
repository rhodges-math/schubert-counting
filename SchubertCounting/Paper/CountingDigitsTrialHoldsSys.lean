module

public import SchubertCounting.Paper.CountingDigitsTrialLower
public import SchubertCounting.Paper.CountingRankDigitSigned
public import SchubertCounting.Paper.CountingRankFullMain
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Systems affine in the signed letters, at any cost list

The free rational matrices `L_R⁻¹ B_f L_V`, `L_R⁻¹` and `L_2⁻¹ L_1` (canonical factors `L` at two
weights) are given by systems affine in the signed letters, read at
several cost lists. A system `(Q, B, C)` with unknowns indexed by a finite type `n` has the output
`C Q⁻¹ B` at costs `a` (`IsSysOutAt`: `Q` is invertible and the output is `C u` with `Q u = B`).
Constants, letters, constant multiples, sums and products of outputs are outputs of systems
built from the same data at every cost list, with the unknowns counted:
* a constant or a letter: one unknown (`isSysOutAt_const`, `isSysOutAt_letter`);
* a sum: the unknowns add (block diagonal system, `IsSysOutAt.add`);
* a product: the unknowns add, plus one unknown for the output of the right factor (block
  triangular system, `IsSysOutAt.mul`).
Indexing the unknowns by `Fin q` gives the systems of the change of weight (`IsSysOutAt.toL`).
-/

@[expose] public section

namespace Counting

open SkewFields Matrix CostChange

variable {k : Type} [Field k] {r : ℕ}

/-- The pencil affine in the signed letters at the costs `a`, for any index types. -/
noncomputable abbrev sgnAt {m n : Type*} (a : Fin r → ℤ)
    (M : Option (Fin r × Bool) → Matrix m n k) :
    Matrix m n (Laur (SkewD k r)) :=
  sgnPencil (constL k r) (letterL k r a) M

/-- A family with the constant matrix `M` and no letter terms. -/
def cstFam {m n : Type*} (M : Matrix m n k) : Option (Fin r × Bool) → Matrix m n k :=
  fun o => if o = none then M else 0

section Pencil

variable {l m n o : Type*} (a : Fin r → ℤ)

/-- A constant family gives the constant pencil. -/
theorem sgnAt_cstFam (M : Matrix m n k) : sgnAt a (cstFam (r := r) M) = M.map (constL k r) :=
  Matrix.ext fun x y => by simp [sgnPencil, cstFam]

/-- The zero family gives the zero pencil. -/
theorem sgnAt_zero : sgnAt a (fun _ => (0 : Matrix m n k)) = 0 :=
  Matrix.ext fun x y => by simp [sgnPencil]

/-- The pencil is additive in the family. -/
theorem sgnAt_add (M M' : Option (Fin r × Bool) → Matrix m n k) :
    sgnAt a (fun o => M o + M' o) = sgnAt a M + sgnAt a M' :=
  Matrix.ext fun x y => by
    simp only [sgnPencil, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    abel

/-- The pencil commutes with negation. -/
theorem sgnAt_neg (M : Option (Fin r × Bool) → Matrix m n k) :
    sgnAt a (fun o => -M o) = -sgnAt a M := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← sgnAt_add]
  simpa using sgnAt_zero (m := m) (n := n) (k := k) a

/-- Scaling the family by `c` scales the pencil by `constL c`. -/
theorem sgnAt_smul (c : k) (M : Option (Fin r × Bool) → Matrix m n k) :
    sgnAt a (fun o => c • M o) = (sgnAt a M).map (constL k r c * ·) :=
  Matrix.ext fun x y => by simp [sgnPencil, mul_add, Finset.mul_sum, mul_assoc]

/-- The pencil of a block family is the block matrix of the pencils. -/
theorem sgnAt_fromBlocks (A : Option (Fin r × Bool) → Matrix l n k)
    (B : Option (Fin r × Bool) → Matrix l o k) (C : Option (Fin r × Bool) → Matrix m n k)
    (D : Option (Fin r × Bool) → Matrix m o k) :
    sgnAt a (fun j => fromBlocks (A j) (B j) (C j) (D j)) =
      fromBlocks (sgnAt a A) (sgnAt a B) (sgnAt a C) (sgnAt a D) :=
  Matrix.ext fun x y => by rcases x with x | x <;> rcases y with y | y <;> simp [sgnPencil]

/-- The pencil of stacked rows is the stack of the pencils. -/
theorem sgnAt_fromRows (A : Option (Fin r × Bool) → Matrix l n k)
    (B : Option (Fin r × Bool) → Matrix m n k) :
    sgnAt a (fun j => fromRows (A j) (B j)) = fromRows (sgnAt a A) (sgnAt a B) :=
  Matrix.ext fun x y => by rcases x with x | x <;> simp [sgnPencil]

/-- The pencil of juxtaposed columns is the juxtaposition of the pencils. -/
theorem sgnAt_fromCols (A : Option (Fin r × Bool) → Matrix l n k)
    (B : Option (Fin r × Bool) → Matrix l o k) :
    sgnAt a (fun j => fromCols (A j) (B j)) = fromCols (sgnAt a A) (sgnAt a B) :=
  Matrix.ext fun x y => by rcases y with y | y <;> simp [sgnPencil]

end Pencil

/-- An upper block triangular square with invertible diagonal blocks is invertible. -/
theorem isUnit_fromBlocks_upper {R : Type*} [Ring R] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m R} {X : Matrix m n R} {D : Matrix n n R}
    (hA : IsUnit A) (hD : IsUnit D) : IsUnit (fromBlocks A X 0 D) := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hD
  refine ⟨⟨fromBlocks (↑u : Matrix m m R) X 0 (↑v : Matrix n n R),
    fromBlocks (↑u⁻¹ : Matrix m m R) (-((↑u⁻¹ : Matrix m m R) * X * (↑v⁻¹ : Matrix n n R)))
    0 (↑v⁻¹ : Matrix n n R), ?_, ?_⟩, rfl⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp [Matrix.mul_assoc, ← Matrix.mul_assoc (↑u : Matrix m m R)]
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1 <;> simp [Matrix.mul_assoc]

section One

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `x` is the scalar output `C Q⁻¹ B` at the costs `a` of the system `(Q, B, C)` affine in the
signed letters, with unknowns indexed by `n`: `Q` is invertible and `x = C u` with `Q u = B`. -/
def IsSysOutAt (a : Fin r → ℤ) (Q : Option (Fin r × Bool) → Matrix n n k)
    (B : Option (Fin r × Bool) → Matrix n (Fin 1) k)
    (C : Option (Fin r × Bool) → Matrix (Fin 1) n k) (x : Laur (SkewD k r)) : Prop :=
  IsUnit (sgnAt a Q) ∧ ∃ u : n → Laur (SkewD k r),
    sgnAt a Q *ᵥ u = (fun y => sgnAt a B y 0) ∧ x = ∑ y, sgnAt a C 0 y * u y

/-- **The same system with unknowns indexed by `Fin q`**, as used for the change of weight. -/
theorem IsSysOutAt.toL {a : Fin r → ℤ} {Q : Option (Fin r × Bool) → Matrix n n k}
    {B : Option (Fin r × Bool) → Matrix n (Fin 1) k}
    {C : Option (Fin r × Bool) → Matrix (Fin 1) n k}
    {x : Laur (SkewD k r)} (h : IsSysOutAt a Q B C x) {q : ℕ} (e : n ≃ Fin q) :
    IsSysOutL a (fun o => (Q o).submatrix e.symm e.symm) (fun o => (B o).submatrix e.symm id)
      (fun o => (C o).submatrix id e.symm) x := by
  obtain ⟨⟨U, hU⟩, u, hu, rfl⟩ := h
  have hQ : signedPencilL a (fun o => (Q o).submatrix e.symm e.symm) =
      (sgnAt a Q).submatrix e.symm e.symm := Matrix.ext fun _ _ => rfl
  have hB : signedPencilL a (fun o => (B o).submatrix e.symm id) =
      (sgnAt a B).submatrix e.symm id := Matrix.ext fun _ _ => rfl
  have hC : signedPencilL a (fun o => (C o).submatrix id e.symm) =
      (sgnAt a C).submatrix id e.symm := Matrix.ext fun _ _ => rfl
  refine ⟨(↑U⁻¹ : Matrix n n _).submatrix e.symm e.symm, ?_, ?_, ?_⟩
  · rw [hQ, submatrix_mul_equiv, ← hU, Units.mul_inv, submatrix_one_equiv]
  · rw [hQ, submatrix_mul_equiv, ← hU, Units.inv_mul, submatrix_one_equiv]
  · rw [hC, hB, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_apply]
    have hu' : u = (↑U⁻¹ : Matrix n n _) *ᵥ fun y => sgnAt a B y 0 := by
      rw [← hu, mulVec_mulVec, ← hU, Units.inv_mul, one_mulVec]
    rw [hu']
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
      mul_assoc, id]
    exact Finset.sum_comm

/-- **Outputs at two cost lists vanish together** (the change of weight, definedness part). -/
theorem IsSysOutAt.eq_zero {a a' : Fin r → ℤ} {Q : Option (Fin r × Bool) → Matrix n n k}
    {B : Option (Fin r × Bool) → Matrix n (Fin 1) k}
    {C : Option (Fin r × Bool) → Matrix (Fin 1) n k}
    {x x' : Laur (SkewD k r)} (h : IsSysOutAt a Q B C x) (h' : IsSysOutAt a' Q B C x')
    (hx : x = 0) : x' = 0 := by
  obtain ⟨-, hall⟩ := isSysOutL_transfer a' (h.toL (Fintype.equivFin n))
  by_contra hne
  exact (hall _ (h'.toL (Fintype.equivFin n))).2 hne hx

/-- **The change of weight for a system with `|n|` unknowns**: from the costs `a` to
`a' = ma + ε` the order
of a nonzero output changes from `o` to at least `m o - 2(|n| + 1)`. -/
theorem IsSysOutAt.ord_drop [Fintype k] {a a' : Fin r → ℤ} (m : ℤ) (hm : m = 1 ∨ m = 2)
    (ha : ∀ i, |a' i - m * a i| ≤ 1) {Q : Option (Fin r × Bool) → Matrix n n k}
    {B : Option (Fin r × Bool) → Matrix n (Fin 1) k}
    {C : Option (Fin r × Bool) → Matrix (Fin 1) n k}
    {x x' : Laur (SkewD k r)} (h : IsSysOutAt a Q B C x) (h' : IsSysOutAt a' Q B C x')
    (hx : x ≠ 0) : x' ≠ 0 ∧ m * ordZ x - 2 * (Fintype.card n + 1) ≤ ordZ x' := by
  obtain ⟨-, hall⟩ := changeWeight_holds.1 k r _ _ _ _ a a' m x hm ha
    (h.toL (Fintype.equivFin n)) hx
  obtain ⟨o, o', ho, ho', hb⟩ := hall _ (h'.toL (Fintype.equivFin n))
  have hx' : x' ≠ 0 := by
    intro h0
    rw [h0] at ho'
    simp [ordL] at ho'
  refine ⟨hx', ?_⟩
  rw [ordL_of_ne hx, WithTop.coe_eq_coe] at ho
  rw [ordL_of_ne hx', WithTop.coe_eq_coe] at ho'
  have := abs_le.mp hb
  subst ho ho'
  linarith [this.1]

end One

end Counting
