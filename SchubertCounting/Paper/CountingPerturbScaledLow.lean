module

public import SchubertCounting.Paper.CountingIndependenceMap
public import SchubertCounting.Paper.CountingTangentDual
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.LexOrder

/-! # Lowest-order terms of power series in blocks

For the traces of logarithmic variations: a linear condition that has only the
zero solution at `b = 0` has only the zero solution over the power series in `b`, by looking at
the lowest-order term of a nonzero solution. Here a monomial `m` is a lowest exponent of a family
of power series if some member has a nonzero coefficient at `m` and every member has zero
coefficients strictly below `m` (`LowAt`, `exists_lowAt_min`). On such series the coefficient at
`m` of a product with any series `f` is the constant term of `f` times the coefficient at `m`
(`coeff_mul_lowAt`). This passes to blocks, block matrices (`coeffMat_mul_low`,
`coeffMat_low_mul`) and the chart differentials (`coeffMat_chartDiff`): at the lowest exponent
the coefficients of a solution solve the condition at `b = 0`.
-/

@[expose] public section

namespace Counting

open Matrix MvPowerSeries

variable {σ k : Type*} [CommRing k] {n h : ℕ}

/-- The coefficients of `f` at the exponents strictly below `m` vanish. -/
def LowAt (m : σ →₀ ℕ) (f : MvPowerSeries σ k) : Prop := ∀ j < m, coeff j f = 0

/-- The coefficient at `m` of `f g`, for `g` vanishing below `m`, is `f(0)` times that of `g`. -/
theorem coeff_mul_lowAt {m : σ →₀ ℕ} (f : MvPowerSeries σ k) {g : MvPowerSeries σ k}
    (hg : LowAt m g) : coeff m (f * g) = constantCoeff f * coeff m g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, m)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hjm : j ≤ m := hij ▸ le_add_self
    rcases hjm.lt_or_eq with hlt | heq
    · rw [hg j hlt, mul_zero]
    · subst heq
      exact absurd (by rw [Prod.mk.injEq]; exact ⟨by simpa using hij, rfl⟩) hne
  · intro h0
    exact absurd (Finset.mem_antidiagonal.2 (zero_add m)) h0

/-- Series vanishing below `m` form an ideal. -/
theorem lowAt_mul {m : σ →₀ ℕ} (f : MvPowerSeries σ k) {g : MvPowerSeries σ k}
    (hg : LowAt m g) : LowAt m (f * g) := fun j hj => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ⟨i, l⟩ hil => ?_
  rw [Finset.mem_antidiagonal] at hil
  rw [hg l (lt_of_le_of_lt (hil ▸ le_add_self) hj), mul_zero]

/-- Series vanishing below `m` are closed under addition. -/
theorem lowAt_add {m : σ →₀ ℕ} {f g : MvPowerSeries σ k} (hf : LowAt m f) (hg : LowAt m g) :
    LowAt m (f + g) := fun j hj => by rw [map_add, hf j hj, hg j hj, add_zero]

/-- Zero vanishes below every exponent. -/
theorem lowAt_zero (m : σ →₀ ℕ) : LowAt m (0 : MvPowerSeries σ k) := fun _ _ => map_zero _

/-- Series vanishing below `m` are closed under finite sums. -/
theorem lowAt_sum {m : σ →₀ ℕ} {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ k}
    (hf : ∀ i, LowAt m (f i)) : LowAt m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowAt_zero m
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact lowAt_add (hf i) ih

/-- **A lowest exponent** of a family of power series with a nonzero member. -/
theorem exists_lowAt_min {ι : Type*} (F : ι → MvPowerSeries σ k) (hF : ∃ i, F i ≠ 0) :
    ∃ m : σ →₀ ℕ, (∃ i, coeff m (F i) ≠ 0) ∧ ∀ i, LowAt m (F i) := by
  set S : Set (σ →₀ ℕ) := {m | ∃ i, coeff m (F i) ≠ 0}
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hF
    by_contra h0
    refine hi (MvPowerSeries.ext fun m => ?_)
    by_contra hm
    exact h0 ⟨m, i, by simpa using hm⟩
  obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := σ →₀ ℕ)).has_min S hS
  refine ⟨m, hm, fun i j hj => ?_⟩
  by_contra hne
  exact hmin j ⟨i, hne⟩ hj

/-! ### Blocks and block matrices -/

/-- The coefficients at `m` of the entries of a block. -/
noncomputable def coeffBlk (m : σ →₀ ℕ) :
    Matrix (Fin h) (Fin h) (MvPowerSeries σ k) →+ Matrix (Fin h) (Fin h) k :=
  (coeff (R := k) m).toAddMonoidHom.mapMatrix

/-- The coefficients at `m` of the entries of all blocks of a block matrix. -/
noncomputable def coeffMat (m : σ →₀ ℕ) :
    Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ k)) →+
      Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) k) :=
  (coeffBlk m).mapMatrix

/-- The constant terms of the entries of a block. -/
noncomputable abbrev ccBlk (σ k : Type*) [CommRing k] (h : ℕ) :
    Matrix (Fin h) (Fin h) (MvPowerSeries σ k) →+* Matrix (Fin h) (Fin h) k :=
  (constantCoeff (σ := σ) (R := k)).mapMatrix

/-- Every entry of the block vanishes below `m`. -/
def LowBlk (m : σ →₀ ℕ) (X : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)) : Prop :=
  ∀ i j, LowAt m (X i j)

/-- Every block vanishes below `m`. -/
def LowMat (m : σ →₀ ℕ) (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ k))) :
    Prop :=
  ∀ r c, LowBlk m (M r c)

/-- The entries of `coeffBlk`. -/
@[simp] theorem coeffBlk_apply (m : σ →₀ ℕ) (X : Matrix (Fin h) (Fin h) (MvPowerSeries σ k))
    (i j : Fin h) : coeffBlk m X i j = coeff m (X i j) := rfl

/-- The blocks of `coeffMat`. -/
@[simp] theorem coeffMat_apply (m : σ →₀ ℕ)
    (M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ k))) (r c : Fin n) :
    coeffMat m M r c = coeffBlk m (M r c) := rfl

/-- Blocks vanishing below `m` form a left ideal. -/
theorem lowBlk_mul {m : σ →₀ ℕ} (A : Matrix (Fin h) (Fin h) (MvPowerSeries σ k))
    {X : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)} (hX : LowBlk m X) : LowBlk m (A * X) :=
  fun i j => by rw [Matrix.mul_apply]; exact lowAt_sum _ fun l => lowAt_mul _ (hX l j)

/-- Blocks vanishing below `m` form a right ideal. -/
theorem lowBlk_mul_right {m : σ →₀ ℕ} {X : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)}
    (hX : LowBlk m X) (A : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)) : LowBlk m (X * A) :=
  fun i j => by
    rw [Matrix.mul_apply]
    exact lowAt_sum _ fun l => by rw [mul_comm]; exact lowAt_mul _ (hX i l)

/-- **Lowest order of a product of blocks**, low factor on the right. -/
theorem coeffBlk_mul_low {m : σ →₀ ℕ} (A : Matrix (Fin h) (Fin h) (MvPowerSeries σ k))
    {X : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)} (hX : LowBlk m X) :
    coeffBlk m (A * X) = ccBlk σ k h A * coeffBlk m X := by
  ext i j
  simp only [coeffBlk_apply, Matrix.mul_apply, map_sum, coeff_mul_lowAt _ (hX _ j)]
  rfl

/-- **Lowest order of a product of blocks**, low factor on the left. -/
theorem coeffBlk_low_mul {m : σ →₀ ℕ} {X : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)}
    (hX : LowBlk m X) (A : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)) :
    coeffBlk m (X * A) = coeffBlk m X * ccBlk σ k h A := by
  ext i j
  simp only [coeffBlk_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, coeff_mul_lowAt _ (hX i l), mul_comm]
  rfl

/-- Blocks vanishing below `m` are closed under addition. -/
theorem lowBlk_add {m : σ →₀ ℕ} {X Y : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)}
    (hX : LowBlk m X) (hY : LowBlk m Y) : LowBlk m (X + Y) :=
  fun i j => lowAt_add (hX i j) (hY i j)

/-- The zero block vanishes below every exponent. -/
theorem lowBlk_zero (m : σ →₀ ℕ) : LowBlk m (0 : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)) :=
  fun _ _ => lowAt_zero m

/-- Blocks vanishing below `m` are closed under finite sums. -/
theorem lowMat_sum_blk {m : σ →₀ ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Matrix (Fin h) (Fin h) (MvPowerSeries σ k)} (hf : ∀ i, LowBlk m (f i)) :
    LowBlk m (∑ i ∈ s, f i) := fun x y => by
  rw [Matrix.sum_apply]
  exact lowAt_sum s fun i => hf i x y

/-- **Lowest order of a product of block matrices**, low factor on the right. -/
theorem coeffMat_mul_low {m : σ →₀ ℕ}
    (A : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ k)))
    {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ k))}
    (hM : LowMat m M) :
    LowMat m (A * M) ∧ coeffMat m (A * M) = A.map (ccBlk σ k h) * coeffMat m M := by
  refine ⟨fun r c => ?_, ?_⟩
  · rw [Matrix.mul_apply]; exact lowMat_sum_blk _ fun s => lowBlk_mul _ (hM s c)
  · ext r c : 2
    simp only [coeffMat_apply, Matrix.mul_apply, map_sum, Matrix.map_apply,
      coeffBlk_mul_low _ (hM _ c)]

/-- **Lowest order of a product of block matrices**, low factor on the left. -/
theorem coeffMat_low_mul {m : σ →₀ ℕ}
    {M : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ k))}
    (hM : LowMat m M) (A : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ k))) :
    LowMat m (M * A) ∧ coeffMat m (M * A) = coeffMat m M * A.map (ccBlk σ k h) := by
  refine ⟨fun r c => ?_, ?_⟩
  · rw [Matrix.mul_apply]; exact lowMat_sum_blk _ fun s => lowBlk_mul_right (hM r s) _
  · ext r c : 2
    simp only [coeffMat_apply, Matrix.mul_apply, map_sum, Matrix.map_apply,
      coeffBlk_low_mul (hM r _)]

/-- Block matrices vanishing below `m` are closed under addition. -/
theorem lowMat_add {m : σ →₀ ℕ}
    {M N : Matrix (Fin n) (Fin n) (Matrix (Fin h) (Fin h) (MvPowerSeries σ k))}
    (hM : LowMat m M) (hN : LowMat m N) : LowMat m (M + N) :=
  fun r c => lowBlk_add (hM r c) (hN r c)

/-- A single block vanishing below `m`. -/
theorem lowMat_single {m : σ →₀ ℕ} (r c : Fin n) {X : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)}
    (hX : LowBlk m X) : LowMat m (Matrix.single r c X) := fun r' c' => by
  rw [Matrix.single_apply]
  split_ifs
  exacts [hX, lowBlk_zero m]

/-- Coefficients of a single block. -/
theorem coeffMat_single (m : σ →₀ ℕ) (r c : Fin n)
    (X : Matrix (Fin h) (Fin h) (MvPowerSeries σ k)) :
    coeffMat m (Matrix.single r c X) = Matrix.single r c (coeffBlk m X) := by
  ext r' c' : 2
  simp only [coeffMat_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- **The chart differentials at the lowest order**: for directions vanishing below `m`, the
differential vanishes below `m`, and its coefficients at `m` are the differential at the constant
terms of the parameters in the directions of the coefficients at `m`. -/
theorem coeffMat_chartDiff {m : σ →₀ ℕ} (w : List (Fin (n - 1))) (ch : List Bool)
    (q ξ : ℕ → Matrix (Fin h) (Fin h) (MvPowerSeries σ k)) (hξ : ∀ j, LowBlk m (ξ j)) :
    LowMat m (chartDiff w ch q ξ) ∧ coeffMat m (chartDiff w ch q ξ) =
      chartDiff w ch (fun j => ccBlk σ k h (q j)) fun j => coeffBlk m (ξ j) := by
  induction w generalizing ch q ξ with
  | nil => exact ⟨fun _ _ _ _ => lowAt_zero m, by simp [chartDiff]⟩
  | cons i w ih =>
    cases ch with
    | nil => exact ⟨fun _ _ _ _ => lowAt_zero m, by simp [chartDiff]⟩
    | cons b ch =>
      cases b with
      | true =>
        obtain ⟨h1, h2⟩ := ih ch q ξ hξ
        obtain ⟨h3, h4⟩ := coeffMat_mul_low (permBlock (adjSwap i)) h1
        refine ⟨h3, ?_⟩
        simp only [chartDiff]
        rw [h4, h2, permBlock_map_hom]
      | false =>
        have hs : LowBlk m (ξ 0 * q 0) := lowBlk_mul_right (hξ 0) _
        obtain ⟨h1, h2⟩ := ih ch (fun j => q (j + 1)) (fun j => ξ (j + 1)) fun j => hξ (j + 1)
        obtain ⟨h3, h4⟩ := coeffMat_low_mul (lowMat_single (letterRight i) (letterLeft i) hs)
          (factorProd w ch fun j => q (j + 1))
        obtain ⟨h5, h6⟩ := coeffMat_mul_low (shear (letterRight i) (letterLeft i) (q 0)) h1
        refine ⟨lowMat_add h3 h5, ?_⟩
        simp only [chartDiff, map_add]
        rw [h4, h6, h2, coeffMat_single, coeffBlk_low_mul (hξ 0), factorProd_map_hom, shear_map]

end Counting
