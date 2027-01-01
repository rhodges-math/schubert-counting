module

public import SchubertCounting.Paper.CountingPerturbCyclicExp

/-! # The formal inverse of the change of target is integral

The relative change of target `g ↦ R(g)` and its formal inverse are integral. At the scalar center
the reduced derivative of the target change is the exponent matrix of the rotation values, and its
invertible reduction gives an integral formal inverse by recursion on degree.

Over a valued field in which nonzero integers have value `0` (residue characteristic `0`):
* `val_det_sub_pos`: determinants of entrywise congruent integral matrices are congruent;
* `inv_integral`: an integral matrix with determinant of value `0` has an integral inverse;
* **`rotKappa_inv_integral`**: `κ` has an integral inverse (`det κ ≡ det rotExp ≠ 0`);
* **`rotChange_formal_inverse`**: the change of target has a two-sided formal inverse with
  integral Taylor coefficients.
-/

@[expose] public section

namespace Counting

open Finset MvPowerSeries Equiv LinearOrderedAddCommGroupWithTop

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
variable {v : AddValuation K Γ₀} {n : ℕ}

/-- Integers have nonnegative value. -/
theorem val_intCast_nonneg (m : ℤ) : 0 ≤ v (m : K) := by
  have hn : ∀ k : ℕ, 0 ≤ v (k : K) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact le_trans (le_min ih (by rw [AddValuation.map_one])) (v.map_add _ _)
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact_mod_cast hn k
  · push_cast; rw [AddValuation.map_neg]; exact hn k

/-- The value of a product congruent to an integral product. -/
theorem val_prod_sub_pos {ι : Type*} (s : Finset ι) {a e : ι → K} (he : ∀ i, 0 ≤ v (e i))
    (hae : ∀ i, 0 < v (a i - e i)) : 0 < v (∏ i ∈ s, a i - ∏ i ∈ s, e i) := by
  classical
  have ha : ∀ i, 0 ≤ v (a i) := fun i => by
    have : a i = e i + (a i - e i) := by ring
    rw [this]; exact le_trans (le_min (he i) (hae i).le) (v.map_add _ _)
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx]
    have : a x * ∏ i ∈ s, a i - e x * ∏ i ∈ s, e i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, e i) + (a x - e x) * ∏ i ∈ s, e i := by ring
    rw [this]
    refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_add _ _)
    · rw [AddValuation.map_mul]; exact lt_of_lt_of_le ih (le_add_of_nonneg_left (ha x))
    · rw [AddValuation.map_mul]
      refine lt_of_lt_of_le (hae x) (le_add_of_nonneg_right ?_)
      rw [val_finset_prod]; exact sum_nonneg fun i _ => he i

/-- **Determinants of congruent integral matrices are congruent.** -/
theorem val_det_sub_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {A E : Matrix ι ι K}
    (hE : ∀ i j, 0 ≤ v (E i j)) (hAE : ∀ i j, 0 < v (A i j - E i j)) :
    0 < v (A.det - E.det) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib]
  refine AddValuation.map_lt_sum v (by simp) fun π _ => ?_
  rw [← mul_sub, val_sign]
  exact val_prod_sub_pos _ (fun i => hE _ _) fun i => hAE _ _

/-- The determinant of an integral matrix is integral. -/
theorem val_det_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K}
    (hA : ∀ i j, 0 ≤ v (A i j)) : 0 ≤ v A.det := by
  rw [Matrix.det_apply']
  refine AddValuation.map_le_sum v fun π _ => ?_
  rw [val_sign, val_finset_prod]
  exact sum_nonneg fun i _ => hA _ _

/-- **An integral matrix whose determinant has value `0` has an integral inverse.** -/
theorem inv_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K}
    (hA : ∀ i j, 0 ≤ v (A i j)) (hdet : v A.det = 0) (i j : ι) : 0 ≤ v (A⁻¹ i j) := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', AddValuation.map_mul,
    AddValuation.map_inv, hdet, neg_zero, zero_add, Matrix.adjugate_apply]
  refine val_det_nonneg fun x y => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · rw [AddValuation.map_one]
    · rw [AddValuation.map_zero]; exact le_top
  · exact hA _ _

/-- The matrix `κ` of the reduced derivative of the change of target. -/
noncomputable def rotKappaMat (T : Matrix (Fin n) (Fin n) K) : Matrix (LowerPos n) (LowerPos n) K :=
  fun e e₀ => rotKappa T e e₀

variable {T : Matrix (Fin n) (Fin n) K}

/-- **`κ` has an integral inverse**: `det κ ≡ det rotExp`, a nonzero integer. -/
theorem rotKappa_inv_integral (hT : IsMongeTarget v T) (hZ : ∀ m : ℤ, m ≠ 0 → v (m : K) = 0) :
    IsUnit (rotKappaMat T).det ∧ ∀ e e₀, 0 ≤ v ((rotKappaMat T)⁻¹ e e₀) := by
  set E : Matrix (LowerPos n) (LowerPos n) K := (rotExpMat n).map (Int.castRingHom K)
  have hE : ∀ e e₀, 0 ≤ v (E e e₀) := fun e e₀ => val_intCast_nonneg _
  have hκE : ∀ e e₀, 0 < v (rotKappaMat T e e₀ - E e e₀) := fun e e₀ =>
    rotKappa_sub_rotExp hT e e₀
  have hκ : ∀ e e₀, 0 ≤ v (rotKappaMat T e e₀) := fun e e₀ => by
    have : rotKappaMat T e e₀ = E e e₀ + (rotKappaMat T e e₀ - E e e₀) := by ring
    rw [this]; exact le_trans (le_min (hE e e₀) (hκE e e₀).le) (v.map_add _ _)
  have hdE : v E.det = 0 := by
    rw [show E = (Int.castRingHom K).mapMatrix (rotExpMat n) from rfl, ← RingHom.map_det]
    exact hZ _ (rotExp_det_ne_zero n)
  have hdet : v (rotKappaMat T).det = 0 := by
    have hd := val_det_sub_pos hE hκE
    have : (rotKappaMat T).det = E.det + ((rotKappaMat T).det - E.det) := by ring
    rw [this, AddValuation.map_add_eq_of_lt_left v (by rw [hdE]; exact hd), hdE]
  have hne : (rotKappaMat T).det ≠ 0 := fun h0 => by
    rw [h0, AddValuation.map_zero] at hdet; exact top_ne_zero hdet
  exact ⟨isUnit_iff_ne_zero.2 hne, inv_integral hκ hdet⟩

/-- The inverse `κ⁻¹ ⊗ I_h` of the linear part of the change of target. -/
noncomputable def rotInvLin (T : Matrix (Fin n) (Fin n) K) (h : ℕ) :
    Matrix (LowerPos n × Fin h × Fin h) (LowerPos n × Fin h × Fin h) K :=
  fun p q => (rotKappaMat T)⁻¹ p.1 q.1 * (if p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then 1 else 0)

/-- `κ⁻¹ ⊗ I_h` is a right inverse of the linear part of the change of target. -/
theorem linPart_mul_rotInvLin (hT : IsMongeTarget v T) (hu : IsUnit (rotKappaMat T).det)
    (h : ℕ) : linPart (rotChange T h) * rotInvLin T h = 1 := by
  have hκ : rotKappaMat T * (rotKappaMat T)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  ext ⟨e, a, b⟩ ⟨e', a', b'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, linPart_rotChange hT, rotInvLin]
  have hs : ∀ e₀ : LowerPos n, ∑ α : Fin h, ∑ β : Fin h,
      rotKappa T e e₀ * (if a = α ∧ b = β then 1 else 0) *
        ((rotKappaMat T)⁻¹ e₀ e' * if α = a' ∧ β = b' then 1 else 0) =
      rotKappaMat T e e₀ * (rotKappaMat T)⁻¹ e₀ e' * (if a = a' ∧ b = b' then 1 else 0) := by
    intro e₀
    rw [sum_eq_single a (fun α _ hα => sum_eq_zero fun β _ => by simp [Ne.symm hα]) (by simp),
      sum_eq_single b (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)]
    simp only [and_self, ↓reduceIte, mul_one, rotKappaMat]
    split_ifs <;> ring
  simp only [hs]
  rw [← sum_mul, ← Matrix.mul_apply, hκ, Matrix.one_apply, Matrix.one_apply]
  by_cases he : e = e'
  · subst he
    by_cases hab : a = a' ∧ b = b'
    · obtain ⟨rfl, rfl⟩ := hab; simp
    · rw [ite_eq_right hab, mul_zero, ite_eq_right]
      intro h'; simp only [Prod.mk.injEq, true_and] at h'; exact hab h'
  · rw [ite_eq_right he, zero_mul, ite_eq_right]
    intro h'; exact he (Prod.ext_iff.1 h').1

/-- **The formal inverse of the change of target is integral.** The change of target
`rotChange T h` (relative variations of `g` ↦ those of `R(g)`) has no constant term, integral
coefficients, and a two-sided formal inverse `G` with integral coefficients; its linear part has
the integral inverse `κ⁻¹ ⊗ I_h`. -/
theorem rotChange_formal_inverse (hT : IsMongeTarget v T)
    (hZ : ∀ m : ℤ, m ≠ 0 → v (m : K) = 0) (h : ℕ) :
    linPart (rotChange T h) * rotInvLin T h = 1 ∧ (∀ p q, 0 ≤ v (rotInvLin T h p q)) ∧
      (∀ p, constantCoeff (formalInv (rotInvLin T h) (rotChange T h) p) = 0) ∧
      (∀ p, (rotChange T h p).subst (formalInv (rotInvLin T h) (rotChange T h)) = X p) ∧
      (∀ p, (formalInv (rotInvLin T h) (rotChange T h) p).subst (rotChange T h) = X p) ∧
      ∀ p, formalInv (rotInvLin T h) (rotChange T h) p ∈ intSeries v _ := by
  obtain ⟨hu, hint⟩ := rotKappa_inv_integral hT hZ
  have hA := linPart_mul_rotInvLin hT hu h
  have hAi : ∀ p q, 0 ≤ v (rotInvLin T h p q) := fun p q => by
    rw [rotInvLin, AddValuation.map_mul]
    refine add_nonneg (hint _ _) ?_
    split_ifs
    · rw [AddValuation.map_one]
    · rw [AddValuation.map_zero]; exact le_top
  have hF := constantCoeff_rotChange hT h
  obtain ⟨h1, h2, h3, -, -⟩ := formal_inverse hF hA
  exact ⟨hA, hAi, h1, h2, h3,
    formalInv_mem_intSeries hF hA (rotChange_mem hT h) hAi⟩

end Counting
