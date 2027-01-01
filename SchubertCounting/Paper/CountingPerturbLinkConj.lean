module

public import SchubertCounting.Paper.CountingPerturbLink
public import SchubertCounting.Paper.CountingPerturbEquivariantConj

/-! # Conjugation of the family `g(b)`

The block is equivariant under simultaneous conjugation of the arguments by `GL_h(ℂ)`:
conjugating all variables `b_f ↦ u b_f u⁻¹` conjugates every relative block of the family `g(b)`,
`famPoly ↦ u famPoly u⁻¹` (`famPoly_conj`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {a a' z : Equiv.Perm (Fin n)} {h : ℕ} {K : Type*} [Field K] [Algebra ℂ K]

omit [Algebra ℂ K] in
/-- Conjugating the arguments conjugates the block of variables `b_f`. -/
theorem bPoly_conj (u : (Matrix (Fin h) (Fin h) K)ˣ) (f : AllowedPos z) :
    (bPoly z h K f).map (conjPoly u) =
      (u : Matrix (Fin h) (Fin h) K).map MvPolynomial.C * bPoly z h K f *
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C := by
  refine Matrix.ext fun i l => ?_
  simp only [Matrix.map_apply, bPoly, conjPoly_X, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  rw [MvPolynomial.C_mul]
  ring

omit [Algebra ℂ K] in
/-- Conjugation of a scalar multiple of `I_h + M`. -/
theorem conj_smul_one_add (u : (Matrix (Fin h) (Fin h) K)ˣ)
    (M : Matrix (Fin h) (Fin h) (MvPolynomial (AllowedPos z × Fin h × Fin h) K))
    (c : MvPolynomial (AllowedPos z × Fin h × Fin h) K) :
    (u : Matrix (Fin h) (Fin h) K).map MvPolynomial.C * (c • (1 + M)) *
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C =
      c • (1 + (u : Matrix (Fin h) (Fin h) K).map MvPolynomial.C * M *
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C) := by
  have hu : (u : Matrix (Fin h) (Fin h) K).map
      (MvPolynomial.C (σ := AllowedPos z × Fin h × Fin h)) *
      (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hu]

variable (a a' z h) in
/-- **Conjugating the arguments conjugates the relative blocks of the family `g(b)`.** -/
theorem famPoly_conj (L : Label n (numParams a a' z)) (q : Fin (numParams a a' z) → K)
    (t : AllowedPos z → K) (u : (Matrix (Fin h) (Fin h) K)ˣ) (r c : Fin n) :
    (famPoly a a' z h L q t r c).map (conjPoly u) =
      (u : Matrix (Fin h) (Fin h) K).map MvPolynomial.C * famPoly a a' z h L q t r c *
        (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C := by
  have hu : (u : Matrix (Fin h) (Fin h) K).map
      (MvPolynomial.C (σ := AllowedPos z × Fin h × Fin h)) *
      (↑u⁻¹ : Matrix (Fin h) (Fin h) K).map MvPolynomial.C = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  unfold famPoly
  split_ifs with hrc
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    have hmap : ∀ (s : Finset (AllowedPos z))
        (F : AllowedPos z → Matrix (Fin h) (Fin h) (MvPolynomial (AllowedPos z × Fin h × Fin h) K)),
        (∑ f ∈ s, F f).map (conjPoly u) = ∑ f ∈ s, (F f).map (conjPoly u) := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Matrix.map_add _ (map_add _), ih]
    rw [hmap]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [conj_smul_one_add, ← bPoly_conj]
    ext i l
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul,
      map_add, conjPoly_C, Matrix.one_apply]
    split_ifs <;> simp
  · rw [Matrix.mul_one, hu, Matrix.map_one _ (map_zero _) (map_one _)]

end Counting
