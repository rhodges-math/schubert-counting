module

public import SchubertCounting.Paper.CountingFixedJoinProductInitial
public import SchubertCounting.Paper.CountingCoeffPathTensor
public import SchubertCounting.Paper.CountingGaussTransferCyclicLaurBasis
public import SchubertCounting.Paper.CountingPerturbCornerTau
public import SchubertCounting.Paper.CountingOrderInterpStarWeighted

/-! # Laurent evaluation and normalization of the exact product output -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields

variable {E : Type} [Field E]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s hX hY : ℕ}

local notation "Chars" => Option (ι ⊕ κ)

/-- Evaluate the Laurent affine coefficients at a pair of constant tuple points. -/
noncomputable def productLaurPencil (C : Chars → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (p : JoinPoint ι × JoinPoint κ) :
    Matrix (Fin s × ProductJoinIndex hX hY p) (Fin s × ProductJoinIndex hX hY p) (Laur E) :=
  tensMat C (productJoinLetter TX TY eX eY p)

/-- The exact Laurent output at a pair of table points. -/
noncomputable def productLaurOutput (C : Chars → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E) (p : JoinPoint ι × JoinPoint κ) :
    Matrix (ProductJoinIndex hX hY p) (ProductJoinIndex hX hY p) (Laur E) :=
  repeatRow u * (productLaurPencil C TX TY eX eY p)⁻¹ * repeatCol v

/-- With constant coefficients the Laurent pencil is the constant image of the ordinary pencil. -/
theorem productLaurPencil_constants (C : Chars → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (p : JoinPoint ι × JoinPoint κ) :
    productLaurPencil (fun l => (C l).map MNSeries.C) TX TY eX eY p =
      (productJoinPencil C TX TY eX eY p).map MNSeries.C := by
  refine Matrix.ext fun i j => ?_
  let K := productJoinLetter TX TY eX eY p
  change (∑ l : Chars, MNSeries.C (C l i.1 j.1) * MNSeries.C (K l i.2 j.2)) =
    MNSeries.C (∑ l : Chars, C l i.1 j.1 * K l i.2 j.2)
  simp only [map_sum, map_mul]

/-- Doubling the parameter commutes with all the fixed evaluations. -/
theorem productLaurPencil_double (C : Chars → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (p : JoinPoint ι × JoinPoint κ) :
    productLaurPencil (fun l => (C l).map orderLaurDouble) TX TY eX eY p =
      (productLaurPencil C TX TY eX eY p).map orderLaurDouble := by
  refine Matrix.ext fun i j => ?_
  let K := productJoinLetter TX TY eX eY p
  change (∑ l : Chars, orderLaurDouble (C l i.1 j.1) * MNSeries.C (K l i.2 j.2)) =
    orderLaurDouble (∑ l : Chars, C l i.1 j.1 * MNSeries.C (K l i.2 j.2))
  simp only [map_sum, map_mul, sampleDouble_C]

/-- Scaling every affine coefficient scales the whole product pencil. -/
theorem productLaurPencil_scale (d : ℤ) (C : Chars → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (p : JoinPoint ι × JoinPoint κ) :
    productLaurPencil (fun l => piScale d (C l)) TX TY eX eY p =
      piScale d (productLaurPencil C TX TY eX eY p) := by
  refine Matrix.ext fun i j => ?_
  let K := productJoinLetter TX TY eX eY p
  change (∑ l : Chars, (piPow d * C l i.1 j.1) * MNSeries.C (K l i.2 j.2)) =
    piPow d * ∑ l : Chars, C l i.1 j.1 * MNSeries.C (K l i.2 j.2)
  simp only [Finset.mul_sum, mul_assoc]

private theorem piScale_mul_left {r c l : Type*} [Fintype c]
    (d : ℤ) (A : Matrix r c (Laur E)) (B : Matrix c l (Laur E)) :
    piScale d A * B = piScale d (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, mul_assoc]

private theorem piScale_mul_right {r c l : Type*} [Fintype c]
    (d : ℤ) (A : Matrix r c (Laur E)) (B : Matrix c l (Laur E)) :
    A * piScale d B = piScale d (A * B) := by
  refine Matrix.ext fun i j => ?_
  simp only [piScale, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← piPow_comm d (A i j), mul_assoc]

/-- The same normalization factor acts on the row for the whole product table. -/
theorem productLaurOutput_rowScale (d : ℤ) (C : Chars → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E) (p : JoinPoint ι × JoinPoint κ) :
    productLaurOutput C TX TY eX eY (fun i => piPow d * u i) v p =
      piScale d (productLaurOutput C TX TY eX eY u v p) := by
  have hr : repeatRow (α := ProductJoinIndex hX hY p) (fun i => piPow d * u i) =
      piScale d (repeatRow u) := by
    refine Matrix.ext fun i j => ?_
    simp only [repeatRow, piScale, Matrix.of_apply, mul_ite, mul_zero]
  simp only [productLaurOutput, hr, piScale_mul_left]

/-- Scaling the whole square changes the output by the inverse factor.
This is the correction in the sign step. -/
theorem productLaurOutput_pencilScale (d : ℤ) (C : Chars → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E) (p : JoinPoint ι × JoinPoint κ)
    (hA : IsUnit (productLaurPencil C TX TY eX eY p).det) :
    productLaurOutput (fun l => piScale d (C l)) TX TY eX eY u v p =
      piScale (-d) (productLaurOutput C TX TY eX eY u v p) := by
  let A := productLaurPencil C TX TY eX eY p
  have he : (piScale d A)⁻¹ = piScale (-d) A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [piScale_mul_left, piScale_mul_right, Matrix.nonsing_inv_mul _ hA]
    refine Matrix.ext fun i j => ?_
    change piPow (-d) * (piPow d * (1 : Matrix _ _ (Laur E)) i j) = _
    rw [← mul_assoc, piPow_mul, neg_add_cancel, piPow_zero, one_mul]
  simp only [productLaurOutput, productLaurPencil_scale]
  change repeatRow u * (piScale d A)⁻¹ * repeatCol v =
      piScale (-d) (repeatRow u * A⁻¹ * repeatCol v)
  rw [he, piScale_mul_right, piScale_mul_left]

private theorem map_repeatRow {R S α : Type*} [DivisionRing R] [DivisionRing S] [DecidableEq α]
    (φ : R →+* S) (u : Fin s → R) :
    (repeatRow (α := α) u).map φ = repeatRow (φ ∘ u) := by
  refine Matrix.ext fun i j => ?_
  simp only [repeatRow, Matrix.map_apply, Matrix.of_apply, apply_ite φ,
      Function.comp_apply, map_zero]

private theorem map_repeatCol {R S α : Type*} [DivisionRing R] [DivisionRing S] [DecidableEq α]
    (φ : R →+* S) (v : Fin s → R) :
    (repeatCol (α := α) v).map φ = repeatCol (φ ∘ v) := by
  refine Matrix.ext fun i j => ?_
  simp only [repeatCol, Matrix.map_apply, Matrix.of_apply, apply_ite φ,
      Function.comp_apply, map_zero]

/-- The whole solved product output commutes with doubling the parameter. -/
theorem productLaurOutput_double (C : Chars → Matrix (Fin s) (Fin s) (Laur E))
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → Laur E) (p : JoinPoint ι × JoinPoint κ)
    (hA : IsUnit (productLaurPencil C TX TY eX eY p).det) :
    productLaurOutput (fun l => (C l).map orderLaurDouble) TX TY eX eY
        (orderLaurDouble ∘ u) (orderLaurDouble ∘ v) p =
      (productLaurOutput C TX TY eX eY u v p).map orderLaurDouble := by
  simp only [productLaurOutput, productLaurPencil_double, map_nonsing_inv _ _ hA,
    Matrix.map_mul, map_repeatRow, map_repeatCol]

/-- The constant Laurent solution is the constant series of the zero-cost table output. -/
theorem productLaurOutput_constants [DecidableEq E] (C : Chars → Matrix (Fin s) (Fin s) E)
    (TX : ι → Matrix (Fin hX) (Fin hX) E) (TY : κ → Matrix (Fin hY) (Fin hY) E)
    (eX : Fin hX) (eY : Fin hY) (u v : Fin s → E) (p : JoinPoint ι × JoinPoint κ)
    (hA : IsUnit (productJoinPencil C TX TY eX eY p)) :
    productLaurOutput (fun l => (C l).map MNSeries.C) TX TY eX eY
      (MNSeries.C ∘ u) (MNSeries.C ∘ v) p =
          (productZeroOutput C TX TY eX eY u v p).map MNSeries.C := by
  obtain ⟨U, hU⟩ := hA
  have hI : (productJoinPencil C TX TY eX eY p)⁻¹ = U.inv := by
    apply Matrix.inv_eq_left_inv
    rw [← hU, U.inv_val]
  have hD := (Matrix.isUnit_iff_isUnit_det _).mp
      (show IsUnit (productJoinPencil C TX TY eX eY p) from ⟨U, hU⟩)
  simp only [productLaurOutput, productLaurPencil_constants,
      productZeroOutput_eq _ _ _ _ _ _ _ _ U hU,
    map_nonsing_inv _ _ hD, Matrix.map_mul, map_repeatRow, map_repeatCol, hI]

end Counting.FixedJoin
