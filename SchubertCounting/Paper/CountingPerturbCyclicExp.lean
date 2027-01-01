module

public import SchubertCounting.Paper.CountingPerturbCyclicDeriv
public import SchubertCounting.Paper.CountingPerturbCyclicRot

/-! # The exponent matrix of the rotation values is invertible

Comparing the costs of the two minors gives the rotation values `ρ_{rs}` of `R(g)`. The diagonal
values are recovered from `ρ_ss`. Differencing `ρ_rs - ρ_ss` in `s` then recovers every vertical
difference in the lower triangle, so this linear transformation is invertible over the integers.

* **`rotPosVal_eq_sum`**: the rotation values of `R(g)` are the transforms of the values of `g`
  by the exponent matrix `rotExp`: `ρ_e = ∑_{e₀} rotExp e e₀ • ω_{e₀}`;
* **`rotExp_det_ne_zero`**: the exponent matrix is invertible (its determinant is a nonzero
  integer): the rotation values of independent values are independent
  (`rotPosVal_linearIndependent`), so no nonzero row combination of `rotExp` vanishes.
-/

@[expose] public section

namespace Counting

open Finset

variable {n b : ℕ}

/-- **The exponent matrix of the rotation values.** -/
noncomputable def rotExpMat (n : ℕ) : Matrix (LowerPos n) (LowerPos n) ℤ := fun e e₀ => rotExp e e₀

/-- A sum of values at lower positions, regrouped by positions. -/
theorem sum_lowerPos_regroup {k : ℕ} (ω : LowerPos n → Fin b → ℚ) (p : Fin k → LowerPos n) :
    ∑ y, ω (p y) = ∑ e₀, ((∑ y, if e₀.row = (p y).row ∧ e₀.col = (p y).col then 1 else 0 : ℤ)
      : ℚ) • ω e₀ := by
  have e1 : ∀ e₀ : LowerPos n, ((∑ y, if e₀.row = (p y).row ∧ e₀.col = (p y).col then 1 else 0 :
      ℤ) : ℚ) • ω e₀ = ∑ y, if e₀ = p y then ω e₀ else 0 := by
    intro e₀
    push_cast
    rw [sum_smul]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : e₀ = p y
    · rw [ite_eq_left (LowerPos.ext_iff.1 h), ite_eq_left h, one_smul]
    · rw [ite_eq_right (fun h' => h (LowerPos.ext h'.1 h'.2)), ite_eq_right h, zero_smul]
  simp only [e1]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_ite_eq' univ (p y), ite_eq_left (mem_univ _)]

/-- **The rotation values are the transforms by the exponent matrix.** -/
theorem rotPosVal_eq_sum (ω : LowerPos n → Fin b → ℚ) (e : LowerPos n) :
    rotPosVal ω e = ∑ e₀, (rotExpMat n e e₀ : ℚ) • ω e₀ := by
  have hce := Fin.le_def.1 e.col_le_row
  set r := e.row.rev with hr
  have hrv : r.val = n - 1 - e.row.val := by rw [hr, Fin.val_rev]; omega
  set x := rotIdx e
  have hx : x.val = e.row.val - e.col.val := rfl
  set p₁ : Fin (n - 1 - r.val) → LowerPos n := fun y =>
    LowerPos.mk (rowsFrom r (rot_hk r) (x.succAbove y)) (colsTo (rot_lt r) y.castSucc) (by
      have := le_succAbove_val x y
      simp only [rowsFrom, colsTo, Fin.le_def, Fin.val_castSucc]; omega)
  set p₂ : Fin (n - 1 - r.val) → LowerPos n := fun y =>
    LowerPos.mk (rowsFrom r (rot_hk r) y.succ) (colsTo (rot_lt r) y.castSucc) (by
      simp only [rowsFrom, colsTo, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
  have h1 : ∑ y : Fin (n - 1 - r.val), natVal ω (r.val + (x.succAbove y : ℕ)) y =
      ∑ y, ω (p₁ y) := by
    refine sum_congr rfl fun y _ => ?_
    have := le_succAbove_val x y
    rw [natVal_eq ω (by omega) (by
      have := (rowsFrom r (rot_hk r) (x.succAbove y)).isLt
      simp only [rowsFrom] at this; exact this)]
    rfl
  have h2 : ∑ y : Fin (n - 1 - r.val), natVal ω (r.val + 1 + y) y = ∑ y, ω (p₂ y) := by
    refine sum_congr rfl fun y _ => ?_
    rw [natVal_eq ω (by omega) (by omega)]
    congr 1
    exact LowerPos.ext (Fin.ext (by simp [p₂, rowsFrom]; omega)) rfl
  have hd : ω (LowerPos.mk e.col e.col le_rfl) =
      ∑ e₀, ((if e₀.row = e.col ∧ e₀.col = e.col then 1 else 0 : ℤ) : ℚ) • ω e₀ := by
    rw [sum_eq_single (LowerPos.mk e.col e.col le_rfl)]
    · simp
    · intro e₀ _ he₀
      rw [ite_eq_right (fun h => he₀ (LowerPos.ext h.1 h.2)), Int.cast_zero, zero_smul]
    · simp
  have hsub := sum_succAbove_sub (natVal ω) r.val x
  rw [h1, h2] at hsub
  have hrs : r.val + x.val = n - 1 - e.col.val := by rw [hx, hrv]; omega
  rw [rotPosVal, rotVal, show n - 1 - (n - 1 - e.col.val) = e.col.val by omega, ← hrv, ← hrs,
    ← hsub, natVal_mk ω e.col e.col le_rfl, hd, sum_lowerPos_regroup ω p₁,
    sum_lowerPos_regroup ω p₂, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e₀ _ => ?_
  rw [← sub_smul, ← add_smul, rotExpMat, rotExp]
  push_cast
  simp only [p₁, p₂, LowerPos.row_mk, LowerPos.col_mk]
  conv_lhs => rw [add_comm]
  rfl

/-- The standard independent values on the lower positions. -/
noncomputable def stdVal (n : ℕ) : LowerPos n → Fin (Fintype.card (LowerPos n)) → ℚ :=
  fun e => Pi.basisFun ℚ _ (Fintype.equivFin _ e)

/-- The standard values are linearly independent over `ℚ`. -/
theorem stdVal_linearIndependent (n : ℕ) : LinearIndependent ℚ (stdVal n) :=
  (Pi.basisFun ℚ _).linearIndependent.comp _ (Fintype.equivFin _).injective

/-- **The exponent matrix of the rotation values is invertible.** -/
theorem rotExp_det_ne_zero (n : ℕ) : (rotExpMat n).det ≠ 0 := by
  intro h0
  have hq : ((rotExpMat n).map (Int.castRingHom ℚ)).det = 0 := by
    rw [show (rotExpMat n).map (Int.castRingHom ℚ) = (Int.castRingHom ℚ).mapMatrix (rotExpMat n)
      from rfl, ← RingHom.map_det, h0, map_zero]
  obtain ⟨c, hc, hcE⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hq
  have hli := rotPosVal_linearIndependent (stdVal_linearIndependent n)
  have hsum : ∑ e, c e • rotPosVal (stdVal n) e = 0 := by
    simp only [rotPosVal_eq_sum, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_eq_zero fun e₀ _ => ?_
    rw [← sum_smul]
    have := congrFun hcE e₀
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, eq_intCast, Pi.zero_apply] at this
    rw [this, zero_smul]
  exact hc (funext (Fintype.linearIndependent_iff.1 hli c hsum))

end Counting
