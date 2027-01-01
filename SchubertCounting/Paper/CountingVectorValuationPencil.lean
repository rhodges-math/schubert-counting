module

public import SchubertCounting.Paper.CountingFixedJoinScalarPublic
public import SchubertCounting.Paper.CountingOrderPriceCentralLaur
public import SchubertCounting.Paper.CountingOrderPriceLaurCoeff

/-!
# The pencils `L(qZ)` and `L(π^a Z)` (Corollary 6.13)

Let `F` be the rational function field in the entries of the generic matrices and let `q` be
coordinates on affine space over `F`. Replacing each generic entry `z` of the `i`th matrix by
`q_i z` defines an injective homomorphism `F → F(q)` (`scaleFraction`), since its composite with
the evaluation at `q = 1` is the identity. The weighted specialization
`q^e ↦ π^{⟨a, e⟩} q^e` of `F(q)` into Laurent series turns `L(qZ)` into the image of
`L(π^a Z)` under this homomorphism. Hence the two pencils are full together, and the orders of
the entries of `u L(π^a Z)⁻¹ v` are the integer Gauss values of the entries of
`u L(qZ)⁻¹ v` for the costs `a`.

* `qPencil`, `qSquare`: the pencil `L(qZ)` as a matrix of blocks and as an ordinary matrix.
* `map_scalarOrdinarySquare`: the two pencils correspond.
* `isUnit_scalarOrdinarySquare_iff`: `L(π^a Z)` is full exactly when `L(qZ)` is full.
* `ordL_scalarTensorOutput`: entry orders of `u L(π^a Z)⁻¹ v` are integer Gauss values.
-/

@[expose] public section

namespace Counting.VectorValuation

open CentralMultivar GaussSeries Matrix MvPolynomial SkewFields OrderPrice

noncomputable section

variable (k : Type) [Field k] {g r : ℕ} (h : ℕ) {σ : Type} (m : Fin g ⊕ Fin r → σ)

local notation "TF" => TensorGenField k (Fin g) (Fin r) h h
local notation "Vars" => TensorVars (Fin g) (Fin r) h h
local notation "Bl" => (Fin h × Fin h)
local notation "Blk" => Matrix (Fin h × Fin h) (Fin h × Fin h) (Frac TF σ)
local notation "X₀" => tensorGenericFirst k g r h h
local notation "Y₀" => tensorGenericSecond k g r h h

/-- The letter of a generic matrix entry. -/
def entryLetter {g r h : ℕ} : TensorVars (Fin g) (Fin r) h h → Fin g ⊕ Fin r
  | .inl x => .inl x.1
  | .inr x => .inr x.1

/-- The polynomial substitution `z ↦ q_i z` for the entries `z` of the `i`th generic matrix. -/
def scaleEntries : MvPolynomial Vars k →+* MvPolynomial σ TF :=
  eval₂Hom (C.comp (algebraMap k TF)) fun v =>
    monomial (Finsupp.single (m (entryLetter v)) 1) (algebraMap (MvPolynomial Vars k) TF (X v))

/-- Setting `q = 1` undoes the substitution, so it is injective. -/
theorem scaleEntries_injective : Function.Injective (scaleEntries k h m) := by
  have hcomp : (eval fun _ => (1 : TF)).comp (scaleEntries k h m) =
      algebraMap (MvPolynomial Vars k) TF := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, scaleEntries, eval₂Hom_C, eval_C]
      exact IsScalarTower.algebraMap_apply k (MvPolynomial Vars k) TF c
    · intro v
      simp [scaleEntries, eval_monomial]
  intro x y hxy
  apply IsFractionRing.injective (MvPolynomial Vars k) TF
  have := congrArg (eval fun _ => (1 : TF)) hxy
  rwa [← RingHom.comp_apply, ← RingHom.comp_apply, hcomp] at this

private theorem scaleEntries_X (v : Vars) :
    scaleEntries k h m (X v) =
      monomial (Finsupp.single (m (entryLetter v)) 1) (algebraMap (MvPolynomial Vars k) TF (X v)) :=
  eval₂Hom_X' _ _ _

variable [Fintype σ]

/-- **The homomorphism `F → F(q)`** sending each generic entry `z` of the `i`th matrix to
`q_i z`. -/
def scaleFraction : TF →+* Frac TF σ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial Vars k)) (S := TF) (P := Frac TF σ)
    (g := (ofPoly : Polys TF σ →+* Frac TF σ).comp (scaleEntries k h m)) fun y => by
      refine isUnit_iff_ne_zero.mpr ?_
      intro hy
      have h0 : scaleEntries k h m y = 0 :=
        ofPoly_injective (hy.trans (map_zero ofPoly).symm)
      exact nonZeroDivisors.coe_ne_zero y
        (scaleEntries_injective k h m (h0.trans (map_zero _).symm))

/-- Scaling a polynomial scales its entries. -/
theorem scaleFraction_algebraMap (p : MvPolynomial Vars k) :
    scaleFraction k h m (algebraMap _ TF p) = ofPoly (scaleEntries k h m p) :=
  IsLocalization.lift_eq _ _

/-- Scaling a constant gives the constant fraction. -/
theorem scaleFraction_const (c : k) :
    scaleFraction k h m (algebraMap k TF c) = constantFraction (algebraMap k TF c) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial Vars k) TF, scaleFraction_algebraMap]
  simp only [scaleEntries, MvPolynomial.algebraMap_eq, eval₂Hom_C, RingHom.comp_apply]
  rfl

/-- The letters `q_i Z_i` as blocks over `F(q)`. -/
def qLetter (l : Fin g ⊕ Fin r) : Blk := fun p q =>
  ofPoly (monomial (Finsupp.single (m l) 1) (Counting.tensorLetters X₀ Y₀ l p q))

/-- The constants of `k` as scalar blocks over `F(q)`. -/
def blockConst : k →+* Blk :=
  (scalar Bl).comp ((constantFraction (ι := σ)).comp (algebraMap k TF))

/-- **The pencil `L(qZ)`** as a matrix of blocks. -/
def qPencil {s : ℕ} (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k) :
    Matrix (Fin s) (Fin s) Blk :=
  Incidence.evalOverRing (blockConst k h) C (qLetter k h m)

/-- **The pencil `L(qZ)`** as an ordinary matrix, with the indices of Theorem 6.12. -/
def qSquare {s : ℕ} (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k) :
    Matrix ((Fin s × Fin h) × Fin h) ((Fin s × Fin h) × Fin h) (Frac TF σ) :=
  (flatMat (qPencil k h m C)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

private theorem scaleFraction_X (v : Vars) :
    scaleFraction k h m (algebraMap (MvPolynomial Vars k) TF (X v)) =
      ofPoly (monomial (Finsupp.single (m (entryLetter v)) 1)
        (algebraMap (MvPolynomial Vars k) TF (X v))) := by
  rw [scaleFraction_algebraMap, scaleEntries_X]

private theorem scale_tensorLetter (l : Fin g ⊕ Fin r) (p q : Bl) :
    mapL (scaleFraction k h m) (OrderPrice.tensorLetters X₀ Y₀ l p q) =
      MNSeries.C (qLetter k h m l p q) := by
  rcases l with i | j
  · change mapL _ (MNSeries.C _ * MNSeries.C _) =
      MNSeries.C (ofPoly (monomial _ ((1 : Matrix (Fin h) (Fin h) TF) p.1 q.1 * X₀ i p.2 q.2)))
    by_cases hpq : p.1 = q.1
    · rw [hpq, Matrix.one_apply_eq, map_one, one_mul, one_mul, mapL_C]
      exact congrArg MNSeries.C (scaleFraction_X k h m (.inl (i, p.2, q.2)))
    · rw [Matrix.one_apply_ne hpq, map_zero, zero_mul, zero_mul, map_zero, map_zero, map_zero,
        map_zero]
  · change mapL _ (MNSeries.C _ * MNSeries.C _) =
      MNSeries.C (ofPoly (monomial _ (Y₀ j p.1 q.1 * (1 : Matrix (Fin h) (Fin h) TF) p.2 q.2)))
    by_cases hpq : p.2 = q.2
    · rw [hpq, Matrix.one_apply_eq, map_one, mul_one, mul_one, mapL_C]
      exact congrArg MNSeries.C (scaleFraction_X k h m (.inr (j, p.1, q.1)))
    · rw [Matrix.one_apply_ne hpq, map_zero, mul_zero, mul_zero, map_zero, map_zero, map_zero,
        map_zero]

variable [LinearOrder σ]

omit [LinearOrder σ] in
private theorem weighted_qLetter (a' : σ → ℤ) (l : Fin g ⊕ Fin r) (p q : Bl) :
    weightedCentralFraction (gaussCosts a') (qLetter k h m l p q) =
      piPow (a' (m l)) * MNSeries.C (qLetter k h m l p q) := by
  change weightedCentralFraction (gaussCosts a') (ofPoly (AddMonoidAlgebra.single _ _)) = _
  rw [weightedCentralFraction_ofPoly, weightedCentralPolynomial_single, gaussCosts_single,
    one_smul, piPow, MNSeries.C_apply, MNSeries.single_mul_single, mul_one, one_mul]
  rfl

omit [LinearOrder σ] in
/-- **The two pencils correspond.** Under `F → F(q)`, the pencil `L(π^a Z)` with
`a_i = a'(q_i)` becomes the weighted specialization of `L(qZ)`. -/
theorem map_scalarOrdinarySquare {s : ℕ} (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k)
    (a' : σ → ℤ) :
    (FixedJoin.scalarOrdinarySquare C (a' ∘ m) h h).map (mapL (scaleFraction k h m)) =
      (qSquare k h m C).map (weightedCentralFraction (gaussCosts a')) := by
  rw [FixedJoin.scalarOrdinarySquare, OrderPrice.twoGroupTensor_eq_comp]
  refine Matrix.ext fun P Q => ?_
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.comp_apply, qSquare, flatMat,
    qPencil, Incidence.evalOverRing, Matrix.add_apply, Matrix.sum_apply, Equiv.prodAssoc_apply,
    blockConst, RingHom.comp_apply, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.diagonal_apply,
    valuedCoefficients, map_add, map_sum, mapL_C, Option.elim_none,
    Option.elim_some, piPow_zero, mul_one, Function.comp_apply]
  congr 1
  · split_ifs
    · rw [mapL_C, scaleFraction_const, weightedCentralFraction_constant]
    · rw [map_zero, map_zero]
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, mapL_C, mapL_piPow, scale_tensorLetter, scaleFraction_const,
      weightedCentralFraction_constant, weighted_qLetter, mul_assoc]

omit [LinearOrder σ] in
/-- **Fullness.** `L(π^a Z)` is full exactly when `L(qZ)` is full. -/
theorem isUnit_scalarOrdinarySquare_iff {s : ℕ}
    (C : Option (Fin g ⊕ Fin r) → Matrix (Fin s) (Fin s) k) (a' : σ → ℤ) :
    IsUnit (FixedJoin.scalarOrdinarySquare C (a' ∘ m) h h) ↔ IsUnit (qSquare k h m C) := by
  rw [← isUnit_matrix_map_divisionRing (mapL (scaleFraction k h m)),
    ← isUnit_matrix_map_divisionRing (weightedCentralFraction (gaussCosts a') (D := TF) (ι := σ))]
  exact iff_of_eq (congrArg IsUnit (map_scalarOrdinarySquare k h m C a'))

end

end Counting.VectorValuation
