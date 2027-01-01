module

public import SchubertCounting.Paper.CountingBitStep3BoundScale
public import SchubertCounting.SkewFields.Constants

/-! # The substitution `𝖦_i ↦ π^{ε_i - ε_0} 𝖦_i` (first paragraph of the proof of Lemma 8.3)

Over `𝔅(𝖦, π) = Frac (Laur D) ι` the evaluation `A(𝖦)` is `fracEval A H`, and the first product
of Lemma 8.3 is `fracOut A H η_r η_c`. The embedding `fracEmbed` into `𝔅(𝖦)((π))` carries them
to `genEval A H` and `genOut A H η_r η_c` (`map_fracEval`, `map_fracOut`).

The substitution `fracScale (bitWeight ε)` multiplies every entry of `𝖦_i` by
`π^{ε_i - ε_0}` and fixes `𝔅(π)`. By (8.4) it sends `A(𝖦)` to `π^{-ε_0} A_ε(𝖦)`
(`fracEval_bit`), so `A_ε(𝖦)` is invertible with `A(𝖦)`, and it sends the first product to
`π^{ε_0}` times the second (`fracOut_bit_mul`). Hence the two products vanish together
(`bit_subst`).
-/

@[expose] public section

namespace Counting.BitStep

open Matrix SkewFields CentralMultivar FixedJoin Preserve

noncomputable section

variable {D : Type} [DivisionRing D] {m a H : ℕ}

/-- `A(𝖦) = ∑_i A_i ⊗ 𝖦_i` over `𝔅(𝖦, π)`, the central fractions over `𝔅(π)`. -/
def fracEval (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (H : ℕ) :
    Matrix (Fin a × Fin H) (Fin a × Fin H) (Frac (Laur D) (FoldedPassiveVar m H)) :=
  divisionPencilTensor foldedFractionConst A (scalarCentralTuple (Laur D) m H)

/-- The product `(η_r ⊗ Id_H) A(𝖦)⁻¹ (η_c ⊗ Id_H)` over `𝔅(𝖦, π)`. -/
def fracOut (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (H : ℕ)
    (ηr ηc : Fin a → Laur D) :
    Matrix (Fin H) (Fin H) (Frac (Laur D) (FoldedPassiveVar m H)) :=
  repeatRow (fun i => foldedFractionConst (ηr i)) * Ring.inverse (fracEval A H) *
    repeatCol (fun i => foldedFractionConst (ηc i))

/-- The weights `ε_i - ε_0` of the entries of `𝖦_i`. -/
def bitWeight (ε : Option (Fin m) → Bool) : FoldedPassiveVar m H → ℤ :=
  fun v => ((ε (some v.1)).toNat : ℤ) - (ε none).toNat

section Maps

variable {E E' : Type*} [DivisionRing E] [DivisionRing E'] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- A ring homomorphism commutes with inverting matrices. -/
theorem inverse_map_hom (f : E →+* E') (M : Matrix n n E) :
    (Ring.inverse M).map f = Ring.inverse (M.map f) := by
  by_cases hM : IsUnit M
  · have hu : IsUnit (M.map f) := (SkewFields.isUnit_map_iff f M).2 hM
    rw [← Ring.inverse_mul_cancel_left (M.map f) ((Ring.inverse M).map f) hu, ← Matrix.map_mul,
      Ring.mul_inverse_cancel M hM, Matrix.map_one _ (map_zero f) (map_one f), mul_one]
  · have hu : ¬ IsUnit (M.map f) := fun h => hM ((SkewFields.isUnit_map_iff f M).1 h)
    rw [Ring.inverse_non_unit _ hM, Ring.inverse_non_unit _ hu, Matrix.map_zero _ (map_zero f)]

omit [Fintype n] [DecidableEq n] in
/-- A ring homomorphism out of a division ring kills only the zero matrix. -/
theorem map_eq_zero_iff_of_hom (f : E →+* E') {p : Type*} (M : Matrix n p E) :
    M.map f = 0 ↔ M = 0 := by
  refine ⟨fun h => Matrix.ext fun i j => ?_, fun h => by rw [h, Matrix.map_zero _ (map_zero f)]⟩
  have := congrFun (congrFun h i) j
  rw [Matrix.map_apply] at this
  exact (map_eq_zero_iff f f.injective).1 this

omit [Fintype n] in
/-- Repeating a mapped row is mapping the repeated row. -/
theorem repeatRow_map_hom (f : E →+* E') (u : Fin a → E) :
    (repeatRow u : Matrix n (Fin a × n) E).map f = repeatRow (fun i => f (u i)) := by
  classical
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.map_apply, repeatRow, Matrix.of_apply]
  by_cases h : x = y.2 <;> simp [h]

omit [Fintype n] in
/-- Repeating a mapped column is mapping the repeated column. -/
theorem repeatCol_map_hom (f : E →+* E') (v : Fin a → E) :
    (repeatCol v : Matrix (Fin a × n) n E).map f = repeatCol (fun i => f (v i)) := by
  classical
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.map_apply, repeatCol, Matrix.of_apply]
  by_cases h : x.2 = y <;> simp [h]

/-- A diagonal matrix with a nonzero constant diagonal entry is invertible. -/
theorem isUnit_diagonal_const {u : E} (hu : u ≠ 0) : IsUnit (diagonal fun _ : n => u) :=
  ⟨⟨diagonal fun _ => u, diagonal fun _ => u⁻¹, by
    rw [diagonal_mul_diagonal, mul_inv_cancel₀ hu, diagonal_one], by
    rw [diagonal_mul_diagonal, inv_mul_cancel₀ hu, diagonal_one]⟩, rfl⟩

end Maps

/-- The embedding sends the central generic matrices over `𝔅(π)` to those over `𝔅`. -/
theorem fracEmbed_tuple (j : Option (Fin m)) (p q : Fin H) :
    fracEmbed (scalarCentralTuple (Laur D) m H j p q) =
      MNSeries.C (scalarCentralTuple D m H j p q) := by
  cases j with
  | none =>
      by_cases h : p = q
      · subst h
        simp [scalarCentralTuple_none]
      · simp [scalarCentralTuple_none, Matrix.one_apply_ne h]
  | some i => exact fracEmbed_var _

/-- `A(𝖦)` over `𝔅(𝖦, π)` embeds as the evaluation `genEval A H` over `𝔅(𝖦)((π))`. -/
theorem map_fracEval (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) :
    (fracEval A H).map fracEmbed = genEval A H := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.map_apply, fracEval, divisionPencilTensor, genEval, letterTensorLaur,
    map_sum, map_mul, fracEmbed_const, fracEmbed_tuple]

/-- Invertibility of `A(𝖦)` does not depend on the realization of `𝔅(𝖦, π)`. -/
theorem isUnit_fracEval_iff (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) :
    IsUnit (fracEval A H) ↔ IsUnit (genEval A H) := by
  rw [← map_fracEval, SkewFields.isUnit_map_iff]

/-- The first product of Lemma 8.3 over `𝔅(𝖦, π)` embeds as `genOut A H η_r η_c`. -/
theorem map_fracOut (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D))
    (ηr ηc : Fin a → Laur D) :
    (fracOut A H ηr ηc).map fracEmbed = genOut A H ηr ηc := by
  rw [fracOut, Matrix.map_mul, Matrix.map_mul, repeatRow_map_hom, repeatCol_map_hom,
    inverse_map_hom, map_fracEval]
  simp only [fracEmbed_const]
  rfl

/-- The substitution on the entries of the generic matrices. -/
theorem fracScale_tuple (ε : Option (Fin m) → Bool) (j : Option (Fin m)) (p q : Fin H) :
    fracScale (bitWeight ε) (scalarCentralTuple (Laur D) m H j p q) =
      foldedFractionConst (piPow (((ε j).toNat : ℤ) - (ε none).toNat)) *
        scalarCentralTuple (Laur D) m H j p q := by
  cases j with
  | none =>
      rw [sub_self, piPow_zero, map_one, one_mul]
      by_cases h : p = q
      · subst h
        simp [scalarCentralTuple_none]
      · simp [scalarCentralTuple_none, Matrix.one_apply_ne h]
  | some i => exact fracScale_var _ (i, p, q)

private theorem piPow_shift (e₀ e : ℤ) (x : Laur D) :
    piPow e₀ * (x * piPow (e - e₀)) = piPow e * x := by
  rw [← piPow_comm, ← mul_assoc, piPow_mul]
  congr 2
  ring

/-- **The substitution sends `A(𝖦)` to `π^{-ε_0} A_ε(𝖦)`**: `A_ε(𝖦) = π^{ε_0} σ(A(𝖦))`. -/
theorem fracEval_bit (ε : Option (Fin m) → Bool)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) :
    fracEval (bitPencil ε A) H =
      diagonal (fun _ => foldedFractionConst (piPow ((ε none).toNat : ℤ))) *
        (fracEval A H).map (fracScale (bitWeight ε)) := by
  refine Matrix.ext fun x y => ?_
  simp only [diagonal_mul, Matrix.map_apply, fracEval, divisionPencilTensor, map_sum, map_mul,
    fracScale_const, fracScale_tuple, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bitPencil, piScale, Matrix.of_apply]
  rw [← piPow_shift ((ε none).toNat : ℤ) ((ε j).toNat : ℤ) (A j x.1 y.1)]
  simp only [map_mul, mul_assoc]

private theorem const_piPow_ne_zero (k : ℤ) :
    foldedFractionConst (ι := FoldedPassiveVar m H) (piPow k : Laur D) ≠ 0 := by
  have hk : (piPow k : Laur D) ≠ 0 := by
    intro h
    have := congrArg (fun x : Laur D => piPow (-k) * x) h
    simp only [piPow_mul, neg_add_cancel, piPow_zero, mul_zero] at this
    exact one_ne_zero this
  exact (map_ne_zero_iff (foldedFractionConst (D := Laur D) (ι := FoldedPassiveVar m H))
    (RingHom.injective _)).2 hk

/-- `A_ε(𝖦)` is invertible over `𝔅(𝖦, π)` when `A(𝖦)` is. -/
theorem isUnit_fracEval_bit (ε : Option (Fin m) → Bool)
    {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} (hA : IsUnit (fracEval A H)) :
    IsUnit (fracEval (bitPencil ε A) H) := by
  rw [fracEval_bit]
  exact (isUnit_diagonal_const (const_piPow_ne_zero _)).mul
    (hA.map (fracScale (bitWeight ε)).mapMatrix)

private theorem repeatCol_diagonal (u : Frac (Laur D) (FoldedPassiveVar m H)) (k : ℤ)
    (hu : u = foldedFractionConst (piPow k)) (ηc : Fin a → Laur D) :
    repeatCol (fun i => foldedFractionConst (ηc i)) * diagonal (fun _ : Fin H => u) =
      diagonal (fun _ : Fin a × Fin H => u) * repeatCol (fun i => foldedFractionConst (ηc i)) := by
  refine Matrix.ext fun x q => ?_
  rw [mul_diagonal, diagonal_mul]
  simp only [repeatCol, Matrix.of_apply]
  split_ifs
  · rw [hu, ← map_mul, ← map_mul, piPow_comm]
  · rw [zero_mul, mul_zero]

/-- **The substitution sends the first product to `π^{ε_0}` times the second**:
`σ(f(𝖦)) = f_ε(𝖦) π^{ε_0}`. -/
theorem fracOut_bit_mul (ε : Option (Fin m) → Bool)
    (A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)) (ηr ηc : Fin a → Laur D) :
    fracOut (bitPencil ε A) H ηr ηc *
        diagonal (fun _ => foldedFractionConst (piPow ((ε none).toNat : ℤ))) =
      (fracOut A H ηr ηc).map (fracScale (bitWeight ε)) := by
  set u := foldedFractionConst (ι := FoldedPassiveVar m H) (piPow ((ε none).toNat : ℤ) : Laur D)
  have hDg : IsUnit (diagonal fun _ : Fin a × Fin H => u) :=
    isUnit_diagonal_const (const_piPow_ne_zero _)
  rw [fracOut, fracEval_bit, Ring.inverse_mul (Or.inl hDg), Matrix.mul_assoc,
    repeatCol_diagonal u _ rfl]
  have hc : Ring.inverse (diagonal fun _ : Fin a × Fin H => u) * diagonal (fun _ => u) = 1 :=
    Ring.inverse_mul_cancel _ hDg
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Ring.inverse _) (diagonal _), hc, Matrix.one_mul, fracOut, Matrix.map_mul,
    Matrix.map_mul, repeatRow_map_hom, repeatCol_map_hom, inverse_map_hom]
  simp only [fracScale_const, Matrix.mul_assoc]

/-- **First paragraph of the proof of Lemma 8.3.** If `A(𝖦)` is invertible, so is `A_ε(𝖦)`,
and for every row `η_r` and column `η_c` the two products of Lemma 8.3 vanish together. -/
theorem bit_subst (ε : Option (Fin m) → Bool)
    {A : Option (Fin m) → Matrix (Fin a) (Fin a) (Laur D)} (hA : IsUnit (genEval A H)) :
    IsUnit (genEval (bitPencil ε A) H) ∧ ∀ ηr ηc : Fin a → Laur D,
      (genOut (bitPencil ε A) H ηr ηc = 0 ↔ genOut A H ηr ηc = 0) := by
  have hF : IsUnit (fracEval A H) := (isUnit_fracEval_iff A).2 hA
  refine ⟨(isUnit_fracEval_iff _).1 (isUnit_fracEval_bit ε hF), fun ηr ηc => ?_⟩
  rw [← map_fracOut, ← map_fracOut, map_eq_zero_iff_of_hom, map_eq_zero_iff_of_hom,
    ← map_eq_zero_iff_of_hom (fracScale (bitWeight ε)) (fracOut A H ηr ηc),
    ← fracOut_bit_mul ε A, (isUnit_diagonal_const (const_piPow_ne_zero _)).mul_left_eq_zero]

end

end Counting.BitStep
