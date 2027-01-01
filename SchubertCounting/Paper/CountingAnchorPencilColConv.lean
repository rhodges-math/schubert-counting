module

public import SchubertCounting.Paper.CountingAnchorPencilColPencil
public import SchubertCounting.Paper.CountingOpTransferIncidence

/-!
# The operators `x_i 𝐗_i ⊗ Id` and `Id ⊗ y_j 𝐘_jᵀ` and the matrix `𝐌` of (5.34)

The letters of Theorem 6.12 act on `Mat_h(F) ≅ F^{h²}` with the first list on the second tensor
factor and the second list on the first one. So `x_i 𝐗_i` becomes `Id_h ⊗ x_i 𝐗_i` and `y_j 𝐘_j`
becomes `y_j 𝐘_j ⊗ Id_h`. The incidence operator at these letters is the operator incidence
matrix `𝐌` of (5.34) with the two tensor factors interchanged.

* `kronRight`, `kronLeftOp`: `A ↦ Id_h ⊗ A` and `A ↦ Aᵀ ⊗ Id_h` (the latter reverses products).
* `operator_kron`: the incidence operator at `Id_h ⊗ X_j` and `Y_j ⊗ Id_h`, entry by entry.
* `colIncidence_apply`: the matrix `𝐌` of the pencil of Lemma 6.10 is `𝐌` of (5.34) at
  `(q, 𝐗, 𝐘)`, with the tensor factors interchanged.
-/

@[expose] public section

namespace Counting.AnchorColumn

open Matrix MulOpposite Incidence OpTransfer CentralMultivar GaussSeries SkewFields
  VectorValuation OrderPrice BruhatIntervals.TypeA
open scoped Kronecker

noncomputable section

section Kron

variable {R : Type*} [CommRing R] {h : ℕ}

local notation "Bl" => Matrix (Fin h × Fin h) (Fin h × Fin h) R

/-- `A ↦ Id_h ⊗ A`. -/
def kronRight : Matrix (Fin h) (Fin h) R →+* Bl where
  toFun A := (1 : Matrix (Fin h) (Fin h) R) ⊗ₖ A
  map_one' := one_kronecker_one
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  map_zero' := kronecker_zero _
  map_add' A B := kronecker_add _ _ _

/-- `A ↦ Aᵀ ⊗ Id_h`, which reverses products, into the opposite ring. -/
def kronLeftOp : Matrix (Fin h) (Fin h) R →+* Blᵐᵒᵖ where
  toFun A := op (Aᵀ ⊗ₖ (1 : Matrix (Fin h) (Fin h) R))
  map_one' := by rw [transpose_one, one_kronecker_one, op_one]
  map_mul' A B := by
    rw [← op_mul, ← mul_kronecker_mul, Matrix.one_mul, transpose_mul]
  map_zero' := by rw [transpose_zero, zero_kronecker, op_zero]
  map_add' A B := by rw [transpose_add, add_kronecker, op_add]

variable {n : ℕ} (a a' z : Equiv.Perm (Fin n))

/-- **The incidence operator at `Id_h ⊗ X_j` and `Y_j ⊗ Id_h`**, entry by entry. -/
theorem operator_kron (X Y : ℕ → Matrix (Fin h) (Fin h) R) (e : LowerPos n) (f : AllowedPos z)
    (p q : Fin h × Fin h) :
    operator a a' z (fun j => kronRight (X j)) (fun j => Y j ⊗ₖ (1 : Matrix (Fin h) (Fin h) R))
        e f p q =
      shearX a z X e.row f.1.row p.2 q.2 *
        shearXInv a' z (fun j => (Y j)ᵀ) f.1.col e.col q.1 p.1 := by
  have hX : shearX a z (fun j => kronRight (X j)) = (shearX a z X).map kronRight := by
    rw [shearX, shearX, shearList_map]
    rfl
  have hY : (op ∘ fun j => Y j ⊗ₖ (1 : Matrix (Fin h) (Fin h) R)) =
      (kronLeftOp ∘ fun j => (Y j)ᵀ) := by
    funext j
    simp only [Function.comp_apply, kronLeftOp, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, transpose_transpose]
  have hC : columnCoeffs a' z (fun j => Y j ⊗ₖ (1 : Matrix (Fin h) (Fin h) R)) =
      fun i j => (shearXInv a' z (fun j => (Y j)ᵀ) i j)ᵀ ⊗ₖ (1 : Matrix (Fin h) (Fin h) R) := by
    funext i j
    rw [columnCoeffs, hY, shearXInv, ← shearListInv_map, ← shearXInv]
    rfl
  rw [operator, entries, hX, hC, Matrix.map_apply]
  change ((1 : Matrix (Fin h) (Fin h) R) ⊗ₖ shearX a z X e.row f.1.row *
    (shearXInv a' z (fun j => (Y j)ᵀ) f.1.col e.col)ᵀ ⊗ₖ (1 : Matrix (Fin h) (Fin h) R)) p q = _
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, kronecker_apply, transpose_apply,
    mul_comm]

end Kron

section Letters

variable {D ι : Type*} [Field D] [Fintype ι]

/-- A central monomial with a product coefficient. -/
theorem ofPoly_single_mul (e : ι →₀ ℕ) (a b : D) :
    (ofPoly (AddMonoidAlgebra.single e (a * b)) : Frac D ι) =
      constantFraction a * ofPoly (AddMonoidAlgebra.single e 1) * constantFraction b := by
  have h : AddMonoidAlgebra.single e (a * b) =
      AddMonoidAlgebra.single 0 a * AddMonoidAlgebra.single e 1 * AddMonoidAlgebra.single 0 b := by
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, zero_add,
      add_zero, mul_one]
  rw [h, map_mul, map_mul]
  rfl

/-- Constant fractions of the entries of the identity matrix. -/
theorem constantFraction_one_apply {h : ℕ} (i j : Fin h) :
    (constantFraction ((1 : Matrix (Fin h) (Fin h) D) i j) : Frac D ι) =
      (1 : Matrix (Fin h) (Fin h) (Frac D ι)) i j := by
  by_cases hij : i = j
  · rw [hij, Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]

end Letters

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (K : Type) [Field K] (h : ℕ)

local notation "α" => Fin.revPerm * u
local notation "α′" => Fin.revPerm * v
local notation "ζ" => Fin.revPerm * w
local notation "Idx" => ChartAnchorVar u v w
local notation "g" => paramCount α ζ
local notation "r" => paramCount α′ ζ
local notation "M" => Fintype.card (AllowedPos ζ)
local notation "TF" => TensorGenField K (Fin (g + M)) (Fin r) h h
local notation "F" => Frac TF Idx

/-- The Deodhar parameter `q_i` as a variable of `(q, t)`. -/
def qIdx (i : Fin (numParams α α′ ζ)) : Idx := Sum.map id Sum.inl (finSumFinEquiv.symm i)

/-- The variables `q` sit injectively among the variables `(q, t)`. -/
theorem qIdx_injective : Function.Injective (qIdx u v w) := fun _ _ hij =>
  finSumFinEquiv.symm.injective
    (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩ hij)

/-- The variable `q_i` with `i < ℓ(u)` is `x_i`. -/
theorem qIdx_castAdd (i : Fin g) : qIdx u v w (Fin.castAdd r i) = .inl i := by
  simp [qIdx]

/-- The variable `q_(ℓ(u) + j)` is `y_j`. -/
theorem qIdx_natAdd (j : Fin r) : qIdx u v w (Fin.natAdd g j) = .inr (.inl j) := by
  simp [qIdx]

/-- The central indeterminate `q_i`. -/
def qF (i : Fin (numParams α α′ ζ)) : F :=
  ofPoly (AddMonoidAlgebra.single (Finsupp.single (qIdx u v w i) 1) 1)

/-- The generic matrices `𝐗_i` as constant matrices over `F(q, t)`. -/
def XF (i : Fin g) : Matrix (Fin h) (Fin h) F :=
  (tensorGenericFirst K (g + M) r h h (Fin.castAdd M i)).map constantFraction

/-- The generic matrices `𝐘_j` as constant matrices over `F(q, t)`. -/
def YF (j : Fin r) : Matrix (Fin h) (Fin h) F :=
  (tensorGenericSecond K (g + M) r h h j).map constantFraction

/-- The entries of the letter `x_i 𝐗_i ⊗ 1` of the pencil of Lemma 6.10. -/
theorem xOp_apply (i : Fin g) (p1 p2 q1 q2 : Fin h) :
    xOp u v w K h i (p1, p2) (q1, q2) =
      constantFraction ((1 : Matrix (Fin h) (Fin h) TF) p1 q1) *
        ofPoly (AddMonoidAlgebra.single (Finsupp.single (Sum.inl i : Idx) 1) 1) *
        constantFraction (tensorGenericFirst K (g + M) r h h (Fin.castAdd M i) p2 q2) := by
  have hv : colVar u v w (.inl (Fin.castAdd M i)) = .inl i := by
    simp only [colVar, Fin.addCases_left]
  rw [← hv]
  exact ofPoly_single_mul _ _ _

/-- The entries of the letter `y_j 1 ⊗ 𝐘_j` of the pencil of Lemma 6.10. -/
theorem yOp_apply (j : Fin r) (p1 p2 q1 q2 : Fin h) :
    yOp u v w K h j (p1, p2) (q1, q2) =
      constantFraction (tensorGenericSecond K (g + M) r h h j p1 q1) *
        ofPoly (AddMonoidAlgebra.single (Finsupp.single (Sum.inr (Sum.inl j) : Idx) 1) 1) *
        constantFraction ((1 : Matrix (Fin h) (Fin h) TF) p2 q2) :=
  ofPoly_single_mul _ _ _

/-- The left letters of the pencil of Lemma 6.10 are `L_F^#`-letters tensored with `1`. -/
theorem extendParams_xOp (j : ℕ) :
    extendParams (xOp u v w K h) j =
      kronRight (leftParams α ζ (qF u v w K h) (XF u v w K h) j) := by
  by_cases hj : j < g
  · have hd : j < numParams α α′ ζ := lt_of_lt_of_le hj (Nat.le_add_right _ _)
    have hq : qF u v w K h ⟨j, hd⟩ =
        ofPoly (AddMonoidAlgebra.single (Finsupp.single (Sum.inl ⟨j, hj⟩ : Idx) 1) 1) := by
      rw [qF, show (⟨j, hd⟩ : Fin (numParams α α′ ζ)) = Fin.castAdd r ⟨j, hj⟩ from rfl,
        qIdx_castAdd]
    rw [extendParams, dite_eq_left hj, leftParams, xPart, dite_eq_left ⟨hd, hj⟩, extendParams,
      dite_eq_left hj]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [xOp_apply]
    show _ = (1 : Matrix (Fin h) (Fin h) F) p1 q1 *
      (qF u v w K h ⟨j, hd⟩ • XF u v w K h ⟨j, hj⟩) p2 q2
    rw [Matrix.smul_apply, smul_eq_mul, constantFraction_one_apply, hq, XF, Matrix.map_apply,
      mul_assoc]
  · rw [extendParams, dite_eq_right hj, leftParams, xPart, dite_eq_right (fun h' => hj h'.2),
      extendParams, dite_eq_right hj, one_smul, map_one]

/-- The right letters of the pencil of Lemma 6.10 are transposed `L_G^#`-letters tensored
with `1`. -/
theorem extendParams_yOp (j : ℕ) :
    extendParams (yOp u v w K h) j =
      (rightParams α α′ ζ (qF u v w K h) (YF u v w K h) j)ᵀ ⊗ₖ
        (1 : Matrix (Fin h) (Fin h) F) := by
  have hnum : numParams α α′ ζ = g + r := rfl
  by_cases hj : j < r
  · have hd : g + j < numParams α α′ ζ := by omega
    have hq : qF u v w K h ⟨g + j, hd⟩ =
        ofPoly (AddMonoidAlgebra.single
          (Finsupp.single (Sum.inr (Sum.inl ⟨j, hj⟩) : Idx) 1) 1) := by
      rw [qF, show (⟨g + j, hd⟩ : Fin (numParams α α′ ζ)) = Fin.natAdd g ⟨j, hj⟩ from rfl,
        qIdx_natAdd]
    rw [extendParams, dite_eq_left hj, rightParams, yPart, dite_eq_left hd, extendParams,
      dite_eq_left hj, transpose_smul, transpose_transpose]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [yOp_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul, constantFraction_one_apply,
      hq, YF, Matrix.map_apply]
    ring
  · rw [extendParams, dite_eq_right hj, rightParams, yPart, dite_eq_right (by omega),
      extendParams, dite_eq_right hj, one_smul, transpose_one, transpose_one, one_kronecker_one]

/-- **The operator incidence matrix of the pencil is `𝐌` of (5.34)** at `(q, 𝐗, 𝐘)`, with the
two tensor factors interchanged. -/
theorem colIncidence_apply (e : LowerPos n) (f : AllowedPos ζ) (p q : Fin h × Fin h) :
    colIncidence u v w K h e f p q =
      opIncidence α α′ ζ (qF u v w K h) (XF u v w K h) (YF u v w K h) (e, p.swap)
        (f, q.swap) := by
  have hx : extendParams (xOp u v w K h) =
      fun j => kronRight (leftParams α ζ (qF u v w K h) (XF u v w K h) j) :=
    funext (extendParams_xOp u v w K h)
  have hy : extendParams (yOp u v w K h) = fun j =>
      (rightParams α α′ ζ (qF u v w K h) (YF u v w K h) j)ᵀ ⊗ₖ (1 : Matrix (Fin h) (Fin h) F) :=
    funext (extendParams_yOp u v w K h)
  rw [colIncidence, hx, hy, operator_kron]
  simp only [transpose_transpose, opIncidence, kroneckerMap_apply, transpose_apply, Prod.fst_swap,
    Prod.snd_swap]
  rfl

end

end Counting.AnchorColumn
