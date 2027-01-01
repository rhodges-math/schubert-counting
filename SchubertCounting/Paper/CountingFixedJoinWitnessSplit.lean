module

public import SchubertCounting.Paper.CountingFixedJoinWitnessReflection
public import SchubertCounting.Paper.CountingDetOrderRegular

/-! # Split passive evaluation of affine Laurent witnesses -/

@[expose] public section

namespace Counting.FixedJoin

open Matrix SkewFields GaussSeries

section Ring

variable {E D S : Type} [DivisionRing E] [DivisionRing D] [DivisionRing S] {h : ℕ}

private theorem splitSeriesHom_mapL_scalar (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (z : Laur E) :
    splitSeriesHom ρ (mapL φ z) = Matrix.scalar (Fin h) (mapL ψ z) := by
  refine Matrix.ext fun i j => laur_ext fun a => ?_
  change ρ (coeffL (mapL φ z) a) i j = coeffL (Matrix.scalar (Fin h) (mapL ψ z) i j) a
  rw [coeffL_mapL, hφ, Matrix.scalar_apply, Matrix.scalar_apply]
  by_cases hij : i = j <;> simp [hij, coeffL_mapL, coeffL_zero]

private theorem splitSeriesHom_C_entry (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (x : D) (i j : Fin h) :
    splitSeriesHom ρ (MNSeries.C x : Laur D) i j = MNSeries.C (ρ x i j) := by
  apply laur_ext
  intro a
  change ρ (coeffL (MNSeries.C x : Laur D) a) i j = coeffL (MNSeries.C (ρ x i j)) a
  by_cases ha : a = 0 <;> simp [coeffL_C, ha]

/-- Splitting a passive division-ring evaluation gives the tensor evaluation at its
split letters. The ground coefficients act as scalar matrices. -/
theorem laurRegularFlat_evalDivisionPencil {ι m n : Type*} [Fintype ι]
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (φ : E →+* D) (ψ : E →+* S)
    (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (C : Option ι → Matrix m n (Laur E)) (Y : ι → D) :
    laurRegularFlat ρ (evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l))) =
      letterTensorLaur ψ C (optLetter (fun l => ρ (Y l))) := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  change splitSeriesHom ρ (mapL φ (C none i j) +
      ∑ l, mapL φ (C (some l) i j) * MNSeries.C (Y l)) a b =
    ∑ l, mapL ψ (C l i j) * MNSeries.C (optLetter (fun l => ρ (Y l)) l a b)
  rw [Fintype.sum_option, map_add, Matrix.add_apply, map_sum, Matrix.sum_apply,
    splitSeriesHom_mapL_scalar ρ φ ψ hφ]
  congr 1
  · by_cases hab : a = b <;> simp [Matrix.scalar_apply, optLetter, hab]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, splitSeriesHom_mapL_scalar ρ φ ψ hφ, Matrix.scalar_apply, Matrix.diagonal_mul,
      splitSeriesHom_C_entry]
    rfl

/-- A coefficient end map becomes its copy-diagonal matrix after splitting. -/
theorem laurRegularFlat_mapL_scalar {m n : Type*} (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (U : Matrix m n (Laur E)) :
    laurRegularFlat ρ (U.map (mapL φ)) = rankKronR (U.map (mapL ψ)) := by
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  change splitSeriesHom ρ (mapL φ (U i j)) a b = if a = b then mapL ψ (U i j) else 0
  rw [splitSeriesHom_mapL_scalar ρ φ ψ hφ, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- Splitting a Laurent matrix unit preserves its inverse. -/
noncomputable def laurRegularFlatUnit {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : D →+* Matrix (Fin h) (Fin h) S) (A : (Matrix m m (Laur D))ˣ) :
    (Matrix (m × Fin h) (m × Fin h) (Laur S))ˣ where
  val := laurRegularFlat ρ A.val
  inv := laurRegularFlat ρ (A⁻¹).val
  val_inv := by rw [← laurRegularFlat_mul, A.mul_inv, laurRegularFlat_one]
  inv_val := by rw [← laurRegularFlat_mul, A.inv_mul, laurRegularFlat_one]

end Ring

section Reflection

variable {E D S ι m p q : Type} [Field E] [DivisionRing D] [Field S]
  [Fintype ι] [LinearOrder ι] [WellFoundedLT ι] [Fintype m] [DecidableEq m] {h bound : ℕ}

local notation "G" => MNSeries (CostGroup ι 0) E
local notation "inc" => (mapL (MNSeries.C : E →+* G))

/-- An integral affine witness over a split passive division ring has an integral free
Laurent realization. The passive split tuple must preserve fullness through the scalar
borders of that realization. -/
theorem exists_integral_freeWitness_of_split (ρ : D →+* Matrix (Fin h) (Fin h) S)
    (φ : E →+* D) (ψ : E →+* S) (hφ : ∀ x, ρ (φ x) = Matrix.scalar (Fin h) (ψ x))
    (Y : ι → D) (hh : 0 < h)
    (hFull : PreservesFullness ψ (optLetter (fun l => ρ (Y l))) bound)
    (hm : Fintype.card m + 1 ≤ bound)
    (C : Option ι → Matrix m m (Laur E)) (U : Matrix p m (Laur E)) (V : Matrix m q (Laur E))
    (A : (Matrix m m (Laur D))ˣ)
    (hA : A.val = evalDivisionPencil (mapL φ) C (fun l => MNSeries.C (Y l)))
    (hInt : IsIntMat (U.map (mapL φ) * (A⁻¹).val * V.map (mapL φ))) :
    ∃ J : (Matrix m m (Laur G))ˣ, J.val = letterPencilLaur C ∧
      IsIntMat (U.map inc * (J⁻¹).val * V.map inc) := by
  let Y' := optLetter (fun l => ρ (Y l))
  let B := laurRegularFlatUnit ρ A
  have hB : B.val = letterTensorLaur ψ C Y' := by
    change laurRegularFlat ρ A.val = _
    rw [hA, laurRegularFlat_evalDivisionPencil ρ φ ψ hφ]
  have hComm (l : Option ι) (a b : Fin h) (x : E) : Commute (Y' l a b) (ψ x) :=
    mul_comm _ _
  have hUnit : IsUnit (letterPencilLaur C) := by
    by_contra hn
    let e : Fin (Fintype.card m) ≃ m := (Fintype.equivFin m).symm
    let eS := Equiv.prodCongr e (Equiv.refl (Fin h))
    have hSing : ¬ IsUnit (letterPencilLaur fun l => (C l).submatrix e e) := by
      intro hc
      change IsUnit ((letterPencilLaur C).submatrix e e) at hc
      exact hn ((isUnit_map_iff (Matrix.reindexRingEquiv (Laur G) e.symm) _).mp hc)
    have ht := letterTensorLaur_singular ψ _ hSing Y' hh hComm
    have hEval := B.isUnit.map (Matrix.reindexRingEquiv (Laur S) eS.symm)
    change IsUnit (B.val.submatrix eS eS) at hEval
    rw [hB] at hEval
    exact ht hEval
  obtain ⟨J, hJ⟩ := hUnit
  refine ⟨J, hJ, isIntMat_of_intMat_fixedTuple_output ψ Y' rfl hh hComm hFull hm C U V J hJ B hB ?_⟩
  have he := laurRegularFlat_isIntMat ρ hInt
  rw [laurRegularFlat_mul, laurRegularFlat_mul, laurRegularFlat_mapL_scalar ρ φ ψ hφ,
    laurRegularFlat_mapL_scalar ρ φ ψ hφ] at he
  exact he

end Reflection

end Counting.FixedJoin
