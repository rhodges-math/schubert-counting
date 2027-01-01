module

public import SchubertCounting.Paper.CountingCoeffPathQuotient
public import SchubertCounting.Paper.CountingCoeffPathTensorBorder

/-!
# Intertwining over the free letters and at tensor points

A coefficientwise intertwining equation persists under generic and tensor evaluation.
On tensor copy blocks the repeated inclusion or projection acts on the original state
indices, giving the pathwise equation used for restriction and quotient.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

variable {E T F ι m n p : Type*} [DivisionRing E] [DivisionRing T] {h : ℕ}

private theorem evalDivisionPencil_sum_diag [Fintype ι] [Fintype n] [DecidableEq n]
    (φ : E →+* T) (C : Option ι → Matrix m n E) (X : ι → T) :
    evalDivisionPencil φ C X =
      (C none).map φ + ∑ f, (C (some f)).map φ * diagonal (fun _ : n => X f) := by
  refine Matrix.ext fun i j => ?_
  simp only [evalDivisionPencil, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, mul_diagonal]

/-- Evaluating an affine pencil on central letters preserves an intertwining equation. -/
theorem evalDivisionPencil_intertwines [Fintype ι] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (φ : E →+* T)
    (C : Option ι → Matrix m m E) (D : Option ι → Matrix n n E)
    (Q P : Matrix m n E) (X : ι → T) (hX : ∀ f c, Commute (X f) (φ c))
    (hC : ∀ f, C f * Q = P * D f) :
    evalDivisionPencil φ C X * Q.map φ = P.map φ * evalDivisionPencil φ D X := by
  simp only [evalDivisionPencil_sum_diag, Matrix.add_mul, Matrix.mul_add, Matrix.sum_mul,
      Matrix.mul_sum]
  rw [← Matrix.map_mul, hC none, Matrix.map_mul]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  have hq : diagonal (fun _ : m => X f) * Q.map φ =
      Q.map φ * diagonal (fun _ : n => X f) := by
    refine Matrix.ext fun i j => ?_
    simp only [diagonal_mul, mul_diagonal, Matrix.map_apply]
    exact (hX f (Q i j)).eq
  rw [Matrix.mul_assoc, hq, ← Matrix.mul_assoc, ← Matrix.map_mul, hC (some f),
    Matrix.map_mul, Matrix.mul_assoc]

private theorem kronR_mul_tensorBorderBlock [Fintype n]
    (φ : E →+* T) (A : Matrix m n E) (B : Matrix n p E) (Y : Matrix (Fin h) (Fin h) T) :
    rankKronR (A.map φ) * tensorBorderBlock φ B Y = tensorBorderBlock φ (A * B) Y := by
  refine Matrix.ext fun ⟨x, a⟩ ⟨y, b⟩ => ?_
  simp [Matrix.mul_apply, Fintype.sum_prod_type, tensorBorderBlock, rankKronR, ite_mul,
    Finset.sum_mul, mul_assoc]

private theorem tensorBorderBlock_mul_rankKronR [Fintype n]
    (φ : E →+* T) (A : Matrix m n E) (B : Matrix n p E) (Y : Matrix (Fin h) (Fin h) T)
    (hY : ∀ a b c, Commute (Y a b) (φ c)) :
    tensorBorderBlock φ A Y * rankKronR (B.map φ) = tensorBorderBlock φ (A * B) Y := by
  refine Matrix.ext fun ⟨x, a⟩ ⟨y, b⟩ => ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, tensorBorderBlock, rankKronR, Matrix.of_apply,
    Matrix.map_apply, map_sum, map_mul, Finset.sum_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_assoc, (hY a b (B f y)).eq, ← mul_assoc]

private theorem divisionPencilTensor_sum_border [Fintype F] (φ : E →+* T)
    (C : F → Matrix m n E) (Y : F → Matrix (Fin h) (Fin h) T) :
    divisionPencilTensor φ C Y = ∑ f, tensorBorderBlock φ (C f) (Y f) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sum_apply]
  rfl

/-- Central tensor evaluation takes an intertwining equation to the repeated equation. -/
theorem divisionPencilTensor_intertwines [Fintype F] [Fintype m] [Fintype n]
    (φ : E →+* T) (C : F → Matrix m m E) (D : F → Matrix n n E)
    (Q P : Matrix m n E) (Y : F → Matrix (Fin h) (Fin h) T)
    (hY : ∀ f a b c, Commute (Y f a b) (φ c)) (hC : ∀ f, C f * Q = P * D f) :
    divisionPencilTensor φ C Y * rankKronR (Q.map φ) =
      rankKronR (P.map φ) * divisionPencilTensor φ D Y := by
  simp only [divisionPencilTensor_sum_border, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [tensorBorderBlock_mul_rankKronR φ _ _ _ (hY f), kronR_mul_tensorBorderBlock, hC]

variable {s t : ℕ}

/-- Taking a copy block of an intertwined tensor inverse gives the scalar-coordinate
intertwining equation used by paths. -/
theorem copyBlock_intertwines_of_repeat (A : Matrix (Fin s × Fin h) (Fin s × Fin h) E)
    (A' : Matrix (Fin t × Fin h) (Fin t × Fin h) E) (P Q : Matrix (Fin s) (Fin t) E)
    (hA : A * rankKronR P = rankKronR Q * A') (a b : Fin h) :
    copyBlock A a b * P = Q * copyBlock A' a b := by
  refine Matrix.ext fun i j => ?_
  have he := congrFun (congrFun hA (i, a)) (j, b)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, copyBlock, rankKronR, mul_ite, ite_mul] using he

/-- The dual copy block intertwining equation for a projection. -/
theorem copyBlock_projects_of_repeat (A : Matrix (Fin s × Fin h) (Fin s × Fin h) E)
    (A' : Matrix (Fin t × Fin h) (Fin t × Fin h) E) (Q P : Matrix (Fin t) (Fin s) E)
    (hA : rankKronR Q * A = A' * rankKronR P) (a b : Fin h) :
    Q * copyBlock A a b = copyBlock A' a b * P :=
  (copyBlock_intertwines_of_repeat A' A P Q hA.symm a b).symm

/-- Restricting a repeated matrix-vector product to a copy gives the ordinary product. -/
theorem rankKronR_mulVec_copy [Fintype n] (Q : Matrix m n E)
    (x : n × Fin h → E) (a : Fin h) (i : m) :
    (rankKronR Q *ᵥ x) (i, a) = (Q *ᵥ fun j => x (j, a)) i := by
  simp [rankKronR, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

/-- A repeated source inclusion is injective. -/
theorem rankKronR_mulVec_eq_zero [Fintype n] (Q : Matrix m n E)
    (hQ : ∀ x, Q *ᵥ x = 0 → x = 0) (x : n × Fin h → E)
    (hx : rankKronR Q *ᵥ x = 0) : x = 0 := by
  have hs (a : Fin h) : Q *ᵥ (fun j => x (j, a)) = 0 := by
    funext i
    rw [← rankKronR_mulVec_copy, hx]
    rfl
  funext x
  exact congrFun (hQ _ (hs x.2)) x.1

/-- A repeated target projection is surjective. -/
theorem rankKronR_mulVec_surjective [Fintype n] (Q : Matrix m n E)
    (hQ : Function.Surjective (mulVecRight Q)) :
    Function.Surjective (mulVecRight (rankKronR (h := h) Q)) := by
  intro y
  have h (a : Fin h) : ∃ v : n → E, Q *ᵥ v = fun i => y (i, a) := hQ _
  choose v hv using h
  refine ⟨fun p => v p.2 p.1, ?_⟩
  funext i
  rw [mulVecRight_apply, rankKronR_mulVec_copy]
  exact congrFun (hv i.2) i.1

/-- After extending a coefficient division ring, a source inclusion stays injective. -/
theorem map_matrix_mulVec_eq_zero [Fintype n] (φ : E →+* T) (Q : Matrix m n E)
    (hQ : ∀ x, Q *ᵥ x = 0 → x = 0) (x : n → T)
    (hx : Q.map φ *ᵥ x = 0) : x = 0 := by
  have hk : rightKer Q = ⊥ := LinearMap.ker_eq_bot'.mpr hQ
  have hzero : rightNullity (Q.map φ) = 0 := by
    rw [rightNullity_map_ringHom, rightNullity, hk, finrank_bot]
  have hk' : rightKer (Q.map φ) = ⊥ := (Submodule.eq_of_le_of_finrank_eq bot_le
    (by rw [finrank_bot]; exact hzero.symm)).symm
  exact LinearMap.ker_eq_bot'.mp hk' x hx

/-- After extending a coefficient division ring, a target projection stays surjective. -/
theorem map_matrix_mulVec_surjective [Fintype m] [Fintype n] (φ : E →+* T) (Q : Matrix m n E)
    (hQ : Function.Surjective (mulVecRight Q)) : Function.Surjective (mulVecRight (Q.map φ)) := by
  have h : rightRank (Q.map φ) = Fintype.card m := by
    rw [rightRank_map_ringHom, rightRank, LinearMap.range_eq_top.mpr hQ, finrank_top,
      finrank_columns]
  refine LinearMap.range_eq_top.mp (Submodule.eq_of_le_of_finrank_eq le_top ?_)
  rw [finrank_top, finrank_columns]
  exact h

end Counting
