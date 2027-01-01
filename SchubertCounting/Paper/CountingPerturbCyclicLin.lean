module

public import SchubertCounting.Paper.CountingPerturbMatchingInv

/-! # Linear coefficients of perturbed inverses

At the scalar center the reduced derivative of the target change is the exponent matrix of the
rotation values, with the rows ordered by the target positions, and the block derivative acts by
the same matrix on every entry.

The coefficient of a single variable `s` is a derivation at the constant terms
(`linCoeff_mul`). For a square `M̃ = blockPert M B` perturbed by blocks `B` with constant term
`I_h` this gives the linear coefficients of the inverse:

  `[s] (M̃⁻¹)_{(a,i),(d,j)} = - ∑_{x,y} (M⁻¹)_{ix} M_{xy} [s] (B_{xy})_{ad} (M⁻¹)_{yj}`

(`linCoeff_inv_blockPert`); the constant term of `M̃⁻¹` is `M⁻¹ ⊗ I_h`
(`constantCoeff_inv_blockPert`).
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries

variable {K σ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The coefficient of the variable `s` in a power series (its linear coefficient in `s`). -/
noncomputable def linCoeff {R : Type*} [CommSemiring R] (s : σ) (f : MvPowerSeries σ R) : R :=
  coeff (Finsupp.single s 1) f

/-- The linear coefficient of a sum is the sum of the linear coefficients. -/
theorem linCoeff_add {R : Type*} [CommSemiring R] (s : σ) (f g : MvPowerSeries σ R) :
    linCoeff s (f + g) = linCoeff s f + linCoeff s g := map_add _ _ _

/-- The linear coefficient of a difference is the difference of the linear coefficients. -/
theorem linCoeff_sub {R : Type*} [CommRing R] (s : σ) (f g : MvPowerSeries σ R) :
    linCoeff s (f - g) = linCoeff s f - linCoeff s g := map_sub _ _ _

/-- The linear coefficient of a finite sum is the sum of the linear coefficients. -/
theorem linCoeff_sum {R α : Type*} [CommSemiring R] (s : σ) (t : Finset α)
    (f : α → MvPowerSeries σ R) : linCoeff s (∑ a ∈ t, f a) = ∑ a ∈ t, linCoeff s (f a) :=
  map_sum _ _ _

/-- The linear coefficient of `c f` is `c` times that of `f`. -/
theorem linCoeff_C_mul {R : Type*} [CommSemiring R] (s : σ) (c : R) (f : MvPowerSeries σ R) :
    linCoeff s (C c * f) = c * linCoeff s f := coeff_C_mul _ _ _

/-- Constants have linear coefficient zero. -/
theorem linCoeff_C {R : Type*} [CommSemiring R] (s : σ) (c : R) :
    linCoeff s (C c : MvPowerSeries σ R) = 0 := by
  classical
  rw [linCoeff, coeff_C, ite_eq_right_iff.2]
  intro e
  exact absurd e (Finsupp.single_ne_zero.2 one_ne_zero)

/-- The series `1` has linear coefficient zero. -/
theorem linCoeff_one {R : Type*} [CommSemiring R] (s : σ) :
    linCoeff s (1 : MvPowerSeries σ R) = 0 := by
  rw [← map_one (C (σ := σ) (R := R)), linCoeff_C]

/-- The linear coefficient of `X_t` in the variable `s` is `[s = t]`. -/
theorem linCoeff_X {R : Type*} [CommSemiring R] [DecidableEq σ] (s t : σ) :
    linCoeff s (X t : MvPowerSeries σ R) = if s = t then 1 else 0 := by
  rw [linCoeff, coeff_X]
  by_cases h : s = t
  · simp [h]
  · rw [ite_eq_right_iff.2 fun e => absurd ((Finsupp.single_left_inj one_ne_zero).1 e) h,
      ite_eq_right_iff.2 fun e => absurd e h]

/-- **The linear coefficient is a derivation at the constant terms.** -/
theorem linCoeff_mul {R : Type*} [CommSemiring R] (s : σ) (f g : MvPowerSeries σ R) :
    linCoeff s (f * g) = constantCoeff f * linCoeff s g + linCoeff s f * constantCoeff g := by
  classical
  rw [linCoeff, coeff_mul, Finsupp.antidiagonal_single, sum_map]
  have e : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
  rw [e, sum_pair (by decide)]
  simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
  rfl

/-- The linear coefficient of a product of series with constant term one. -/
theorem linCoeff_prod {R α : Type*} [CommSemiring R] (s : σ) (t : Finset α)
    (f : α → MvPowerSeries σ R) (hf : ∀ a ∈ t, constantCoeff (f a) = 1) :
    linCoeff s (∏ a ∈ t, f a) = ∑ a ∈ t, linCoeff s (f a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [linCoeff_one]
  | insert a t ha ih =>
    rw [prod_insert ha, sum_insert ha, linCoeff_mul, hf a (mem_insert_self _ _), one_mul,
      map_prod, prod_eq_one fun b hb => hf b (mem_insert_of_mem hb), mul_one,
      ih fun b hb => hf b (mem_insert_of_mem hb), add_comm]

/-- The linear coefficient of the inverse of a series with constant term one. -/
theorem linCoeff_inv_of_one (s : σ) {f : MvPowerSeries σ K} (hf : constantCoeff f = 1) :
    linCoeff s f⁻¹ = - linCoeff s f := by
  have hne : constantCoeff f ≠ 0 := by rw [hf]; exact one_ne_zero
  have h1 := congrArg (linCoeff s) (MvPowerSeries.mul_inv_cancel f hne)
  rw [linCoeff_mul, linCoeff_one, hf, one_mul, constantCoeff_inv, hf, inv_one, mul_one] at h1
  exact eq_neg_of_add_eq_zero_left h1

section Matrix

variable {κ μ : Type*} [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
/-- **The derivation rule for matrices of power series.** -/
theorem linCoeff_matrix_mul {R : Type*} [CommSemiring R] (s : σ)
    (A : Matrix ι κ (MvPowerSeries σ R)) (B : Matrix κ μ (MvPowerSeries σ R)) :
    (A * B).map (linCoeff s) = A.map constantCoeff * B.map (linCoeff s) +
      A.map (linCoeff s) * B.map constantCoeff := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, linCoeff_sum, linCoeff_mul,
    sum_add_distrib]

/-- **The linear coefficients of an inverse**: if `A Ai = 1`, then
`[s] Ai = - Ai(0) ([s] A) Ai(0)`. -/
theorem linCoeff_matrix_inv {R : Type*} [CommRing R] (s : σ)
    {A Ai : Matrix ι ι (MvPowerSeries σ R)} (h1 : A * Ai = 1) (h2 : Ai * A = 1) :
    Ai.map (linCoeff s) =
      - (Ai.map constantCoeff * A.map (linCoeff s) * Ai.map constantCoeff) := by
  have hc : Ai.map constantCoeff * A.map constantCoeff = 1 := by
    rw [← Matrix.map_mul, h2]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hl : (A * Ai).map (linCoeff s) = 0 := by
    rw [h1]; ext i j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs
    · exact linCoeff_one s
    · exact map_zero _
  rw [linCoeff_matrix_mul] at hl
  have e := congrArg (Ai.map constantCoeff * ·) hl
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, hc, Matrix.one_mul] at e
  rw [eq_neg_iff_add_eq_zero]
  exact e

end Matrix

section Block

variable {h : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- The constant term of a perturbed square is `M ⊗ I_h`. -/
theorem constantCoeff_blockPert (M : Matrix ι ι K)
    {B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB0 : ∀ i j, (B i j).map constantCoeff = 1) (p q : Fin h × ι) :
    constantCoeff (blockPert M B p q) = M p.2 q.2 * (1 : Matrix (Fin h) (Fin h) K) p.1 q.1 := by
  rw [blockPert, map_mul, constantCoeff_C, ← Matrix.map_apply (f := constantCoeff), hB0]

/-- The inverse of `M ⊗ I_h` is `M⁻¹ ⊗ I_h`. -/
theorem kron_one_mul_inv {M : Matrix ι ι K} (hM : M.det ≠ 0) :
    (Matrix.of fun p q : Fin h × ι => M p.2 q.2 * (1 : Matrix (Fin h) (Fin h) K) p.1 q.1) *
      (Matrix.of fun p q : Fin h × ι => M⁻¹ p.2 q.2 * (1 : Matrix (Fin h) (Fin h) K) p.1 q.1) =
        1 := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hM)
  ext ⟨a, i⟩ ⟨d, j⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq]
  have e : ∀ (c : Fin h) (x : ι), M i x * (if a = c then (1 : K) else 0) *
      (M⁻¹ x j * if c = d then 1 else 0) =
        if c = a then (if a = d then M i x * M⁻¹ x j else 0) else 0 := by
    intro c x
    by_cases hac : a = c
    · subst hac; by_cases had : a = d <;> simp [had]
    · simp [hac, Ne.symm hac]
  simp only [e]
  rw [sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
  by_cases had : a = d
  · subst had
    simp only [↓reduceIte, true_and]
    rw [← Matrix.mul_apply, hMM, Matrix.one_apply]
  · simp [had]

/-- **The constant term of `M̃⁻¹` is `M⁻¹ ⊗ I_h`.** -/
theorem constantCoeff_inv_blockPert {M : Matrix ι ι K} (hM : M.det ≠ 0)
    {B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB0 : ∀ i j, (B i j).map constantCoeff = 1) (hU : IsUnit (blockPert M B).det)
    (p q : Fin h × ι) :
    constantCoeff ((blockPert M B)⁻¹ p q) =
      M⁻¹ p.2 q.2 * (1 : Matrix (Fin h) (Fin h) K) p.1 q.1 := by
  have h2 : (blockPert M B)⁻¹ * blockPert M B = 1 := Matrix.nonsing_inv_mul _ hU
  have hc : ((blockPert M B)⁻¹).map constantCoeff * (blockPert M B).map constantCoeff = 1 := by
    rw [← Matrix.map_mul, h2]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hA : (blockPert M B).map constantCoeff =
      Matrix.of fun p q : Fin h × ι => M p.2 q.2 * (1 : Matrix (Fin h) (Fin h) K) p.1 q.1 := by
    ext p q; exact constantCoeff_blockPert M hB0 p q
  rw [hA] at hc
  have := Matrix.inv_eq_left_inv hc
  have hinv := Matrix.inv_eq_right_inv (kron_one_mul_inv (h := h) hM)
  rw [← Matrix.map_apply (f := constantCoeff), ← this, hinv]
  rfl

/-- **The linear coefficients of `M̃⁻¹`**:
`[s] (M̃⁻¹)_{(a,i),(d,j)} = - ∑_{x,y} (M⁻¹)_{ix} M_{xy} [s] (B_{xy})_{ad} (M⁻¹)_{yj}`. -/
theorem linCoeff_inv_blockPert {M : Matrix ι ι K} (hM : M.det ≠ 0)
    {B : ι → ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ K)}
    (hB0 : ∀ i j, (B i j).map constantCoeff = 1) (hU : IsUnit (blockPert M B).det) (s : σ)
    (a d : Fin h) (i j : ι) :
    linCoeff s ((blockPert M B)⁻¹ (a, i) (d, j)) =
      - ∑ x, ∑ y, M⁻¹ i x * M x y * linCoeff s (B x y a d) * M⁻¹ y j := by
  have h1 : blockPert M B * (blockPert M B)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hU
  have h2 : (blockPert M B)⁻¹ * blockPert M B = 1 := Matrix.nonsing_inv_mul _ hU
  have e := congrFun (congrFun (linCoeff_matrix_inv s h1 h2) (a, i)) (d, j)
  simp only [Matrix.map_apply] at e
  rw [e, Matrix.neg_apply, neg_inj]
  simp only [Matrix.mul_apply, Matrix.map_apply, constantCoeff_inv_blockPert hM hB0 hU,
    Fintype.sum_prod_type, blockPert, linCoeff_C_mul, Matrix.one_apply, sum_mul]
  rw [sum_eq_single d (fun c _ hc => sum_eq_zero fun y _ => sum_eq_zero fun c' _ =>
      sum_eq_zero fun x _ => by simp [hc]) (by simp)]
  refine (sum_congr rfl fun y _ => ?_).trans sum_comm
  rw [sum_eq_single a (fun c _ hc => sum_eq_zero fun x _ => by simp [Ne.symm hc]) (by simp)]
  refine sum_congr rfl fun x _ => ?_
  simp only [↓reduceIte, mul_one]
  ring

end Block

end Counting
