module

public import SchubertCounting.Paper.CountingShearsChart
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The matrix core of the stabilizer of the suffix

Let `F` be a flag with a lower description `F = X P_{z₁}` (`X` lower unitriangular) and an
upper description `F = b₁ P_{a₁} b₂` (`b₁, b₂` upper triangular), over a stably finite ring of
blocks `Q` (for instance `Mat_h(R)` with `R` commutative). Suppose the prefix of length `p` of
`z₁` contains `i` and misses `i + 1`, and has as many letters greater than `i` as the prefix of
`a₁` (the rank criterion at threshold `i`, `countAbove`). The proof:

* the `r` columns of the prefix with pivots greater than `i` already account for the
  projection of the prefix onto the rows below `i`; with blocks, rank at most `rh` from the
  upper description and rank `rh` from the lower one become a one-sided inverse of an `r × r`
  block matrix, which is two-sided by stable finiteness (`exists_prefix_combination`);
* hence row `i + 1` vanishes on the prefix (`prefix_row_eq_zero`), and the prefix contains the
  `i`th coordinate block (`exists_prefix_vector_eq_single`);
* so `I + E_{i,i+1}(M)` fixes `F`: `(I + E_{i,i+1}(M)) F = F b` with `b ∈ B⁺`
  (`shear_mul_eq_mul_upper`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- A square matrix whose entry at `(x, y)` vanishes unless `f y < f x`, for a bounded `f`, is
nilpotent. -/
theorem isNilpotent_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (m : ℕ)
    (hf : ∀ x, f x < m) (N : Matrix ι ι Q) (hN : ∀ x y, ¬ f y < f x → N x y = 0) :
    IsNilpotent N := by
  have key : ∀ k x y, f x < f y + k → (N ^ k) x y = 0 := by
    intro k
    induction k with
    | zero =>
      intro x y h
      rw [pow_zero, Matrix.one_apply_ne]
      rintro rfl
      omega
    | succ k ih =>
      intro x y h
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : f y < f w
      · rw [ih x w (by omega), zero_mul]
      · rw [hN w y hw, mul_zero]
  exact ⟨m, Matrix.ext fun x y => by rw [key m x y (by have := hf x; omega)]; rfl⟩

/-- A square matrix that is unitriangular for an injective bounded grading is invertible. -/
theorem isUnit_of_unitriangular {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (m : ℕ)
    (hf : ∀ x, f x < m) (hinj : Function.Injective f) (S : Matrix ι ι Q)
    (hS : ∀ x y, f x < f y → S x y = 0) (hd : ∀ x, S x x = 1) : IsUnit S := by
  have hN : IsNilpotent (S - 1) := by
    refine isNilpotent_of_lt f m hf _ fun x y hxy => ?_
    rw [Matrix.sub_apply]
    by_cases h : x = y
    · subst h
      rw [hd, Matrix.one_apply_eq, sub_self]
    · rw [Matrix.one_apply_ne h, sub_zero]
      exact hS x y (lt_of_le_of_ne (not_lt.mp hxy) fun he => h (hinj he))
  simpa using hN.isUnit_one_add

variable [IsStablyFiniteRing Q]

/-- **The columns with large pivots span the projection of the prefix**. Every column `t < p` of
`F`, restricted to the rows below `i`, is a combination of the columns `t'' < p` with `z₁(t'') > i`.
-/
theorem exists_prefix_combination (i : Fin (n - 1)) {F X b₁ b₂ : Matrix (Fin n) (Fin n) Q}
    {z₁ a₁ : Equiv.Perm (Fin n)} (hX : IsLowerUni X) (hF : F = X * permBlock z₁)
    (hb₁ : IsUpper b₁) (hb₂ : IsUpper b₂) (hF' : F = b₁ * permBlock a₁ * b₂) (p : ℕ)
    (hcount : countAbove z₁ p (letterLeft i) = countAbove a₁ p (letterLeft i)) :
    ∃ c : Matrix {t : Fin n // t.val < p ∧ letterLeft i < z₁ t} (Fin n) Q,
      ∀ ρ t : Fin n, letterLeft i < ρ → t.val < p →
        F ρ t = ∑ t'' : {t : Fin n // t.val < p ∧ letterLeft i < z₁ t}, F ρ t'' * c t'' t := by
  set L := letterLeft i
  let T := {t : Fin n // t.val < p ∧ L < z₁ t}
  let A := {t : Fin n // t.val < p ∧ L < a₁ t}
  have hFz : ∀ r t, F r t = X r (z₁ t) := fun r t => by rw [hF, mul_permBlock_apply]
  -- the upper description, restricted to the rows below `i`
  let Γ : Matrix {ρ : Fin n // L < ρ} A Q := fun ρ t' => b₁ ρ (a₁ t')
  let Δ : Matrix A (Fin n) Q := fun t' t => b₂ t' t
  have hGD : ∀ (ρ : {ρ : Fin n // L < ρ}) (t : Fin n), t.val < p → F ρ t = (Γ * Δ) ρ t := by
    intro ρ t ht
    rw [hF', Matrix.mul_apply]
    simp only [mul_permBlock_apply]
    rw [← Finset.sum_filter_of_ne (p := fun t' : Fin n => t'.val < p ∧ L < a₁ t')]
    · rw [Finset.sum_subtype (p := fun t' : Fin n => t'.val < p ∧ L < a₁ t') _
        (fun x => by simp)]
      rfl
    · intro t' _ hne
      refine ⟨?_, ?_⟩
      · by_contra h
        exact hne (by rw [hb₂ t' t (by rw [Fin.lt_def]; omega), mul_zero])
      · by_contra h
        exact hne (by rw [hb₁ ρ (a₁ t') (lt_of_le_of_lt (not_lt.mp h) ρ.2), zero_mul])
  let Δ' : Matrix A T Q := fun t' t => b₂ t' t.val
  let Γ' : Matrix T A Q := fun t t' => b₁ (z₁ t.val) (a₁ t')
  have hS : ∀ t t'' : T, (Γ' * Δ') t t'' = X (z₁ t.val) (z₁ t''.val) := by
    intro t t''
    rw [← hFz, hGD ⟨z₁ t.val, t.2.2⟩ t''.val t''.2.1]
    rfl
  have hunit : IsUnit (Γ' * Δ') := by
    refine isUnit_of_unitriangular (fun t : T => (z₁ t.val).val) n (fun t => (z₁ t.val).isLt)
      (fun t t' h => Subtype.ext (z₁.injective (Fin.ext h))) _ (fun t t'' h => ?_) (fun t => ?_)
    · rw [hS]
      exact hX.1 _ _ (Fin.lt_def.mpr h)
    · rw [hS]
      exact hX.2 _
  obtain ⟨Linv, hL⟩ := hunit.exists_left_inv
  have hcard : Fintype.card A = Fintype.card T := by
    simp only [A, T, Fintype.card_subtype]
    exact hcount.symm
  have hright : Δ' * (Linv * Γ') = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (A := Linv * Γ') (B := Δ') hcard.symm).mp
      (by rw [Matrix.mul_assoc, hL])
  refine ⟨Linv * Γ' * Δ, fun ρ t hρ ht => ?_⟩
  have hD : Γ * Δ = Γ * Δ' * (Linv * Γ' * Δ) := by
    rw [Matrix.mul_assoc Γ Δ', ← Matrix.mul_assoc Δ' (Linv * Γ') Δ, hright, Matrix.one_mul]
  have hGD' : ∀ t'' : T, (Γ * Δ') ⟨ρ, hρ⟩ t'' = F ρ t''.val := by
    intro t''
    rw [hGD ⟨ρ, hρ⟩ t''.val t''.2.1]
    rfl
  rw [hGD ⟨ρ, hρ⟩ t ht, hD, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun t'' _ => by rw [hGD']

/-- The letters greater than `i` other than `i + 1` exceed `i + 1`. -/
theorem letterRight_lt_of (i : Fin (n - 1)) {x : Fin n} (h₁ : letterLeft i < x)
    (h₂ : x ≠ letterRight i) : letterRight i < x := by
  have h₂' : x.val ≠ i.val + 1 := fun h => h₂ (Fin.ext h)
  simp only [letterLeft, letterRight, Fin.lt_def] at h₁ ⊢
  omega

/-- **Row `i + 1` vanishes on the prefix** of length `p`. -/
theorem prefix_row_eq_zero (i : Fin (n - 1)) {F X b₁ b₂ : Matrix (Fin n) (Fin n) Q}
    {z₁ a₁ : Equiv.Perm (Fin n)} (hX : IsLowerUni X) (hF : F = X * permBlock z₁)
    (hb₁ : IsUpper b₁) (hb₂ : IsUpper b₂) (hF' : F = b₁ * permBlock a₁ * b₂) (p : ℕ)
    (hp₂ : p ≤ (z₁.symm (letterRight i)).val)
    (hcount : countAbove z₁ p (letterLeft i) = countAbove a₁ p (letterLeft i))
    (t : Fin n) (ht : t.val < p) : F (letterRight i) t = 0 := by
  obtain ⟨c, hc⟩ := exists_prefix_combination i hX hF hb₁ hb₂ hF' p hcount
  have hLR : letterLeft i < letterRight i := by simp [letterLeft, letterRight, Fin.lt_def]
  rw [hc _ t hLR ht]
  refine Finset.sum_eq_zero fun t'' _ => ?_
  have hne : z₁ t''.val ≠ letterRight i := by
    intro h
    have h1 := t''.2.1
    rw [show t''.val = z₁.symm (letterRight i) by rw [← h, Equiv.symm_apply_apply]] at h1
    omega
  rw [hF, mul_permBlock_apply, hX.1 _ _ (letterRight_lt_of i t''.2.2 hne), zero_mul]

/-- **The prefix contains the `i`th coordinate block**: subtracting combinations
of the columns with pivots greater than `i` from the column of pivot `i` clears its rows below
`i`. -/
theorem exists_prefix_vector_eq_single (i : Fin (n - 1)) {F X b₁ b₂ : Matrix (Fin n) (Fin n) Q}
    {z₁ a₁ : Equiv.Perm (Fin n)} (hX : IsLowerUni X) (hF : F = X * permBlock z₁)
    (hb₁ : IsUpper b₁) (hb₂ : IsUpper b₂) (hF' : F = b₁ * permBlock a₁ * b₂) (p : ℕ)
    (hp₁ : (z₁.symm (letterLeft i)).val < p)
    (hcount : countAbove z₁ p (letterLeft i) = countAbove a₁ p (letterLeft i)) :
    ∃ y : Fin n → Q, (∀ t : Fin n, p ≤ t.val → y t = 0) ∧
      ∀ r, ∑ t, F r t * y t = if r = letterLeft i then 1 else 0 := by
  set L := letterLeft i
  set tL := z₁.symm L
  obtain ⟨c, hc⟩ := exists_prefix_combination i hX hF hb₁ hb₂ hF' p hcount
  refine ⟨fun t => (if t = tL then 1 else 0) -
    ∑ t'' : {t : Fin n // t.val < p ∧ L < z₁ t}, if t''.val = t then c t'' tL else 0, ?_, ?_⟩
  · intro t ht
    have h1 : t ≠ tL := fun h => by rw [h] at ht; omega
    simp only [h1, ite_false, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun t'' _ => ite_eq_right fun h => ?_
    have := t''.2.1
    rw [h] at this
    omega
  · intro r
    have hsum : ∑ t, F r t * ((if t = tL then 1 else 0) -
        ∑ t'' : {t : Fin n // t.val < p ∧ L < z₁ t}, if t''.val = t then c t'' tL else 0) =
        F r tL - ∑ t'' : {t : Fin n // t.val < p ∧ L < z₁ t}, F r t'' * c t'' tL := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun t'' _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [hsum]
    by_cases hr : L < r
    · rw [ite_eq_right hr.ne']
      exact sub_eq_zero.mpr (hc r tL hr hp₁)
    · have h0 : ∀ t'' : {t : Fin n // t.val < p ∧ L < z₁ t}, F r t'' = 0 := fun t'' => by
        rw [hF, mul_permBlock_apply]
        exact hX.1 _ _ (lt_of_le_of_lt (not_lt.mp hr) t''.2.2)
      simp only [h0, zero_mul, Finset.sum_const_zero, sub_zero]
      rw [hF, mul_permBlock_apply, Equiv.apply_symm_apply]
      split_ifs with h
      · rw [h]
        exact hX.2 L
      · exact hX.1 r L (lt_of_le_of_ne (not_lt.mp hr) h)

/-- **The matrix statement.** Under the hypotheses above, `I + E_{i,i+1}(M)` fixes the flag of `F`
for every block `M`: `(I + E_{i,i+1}(M)) F = F b` with `b ∈ B⁺`. -/
theorem shear_mul_eq_mul_upper (i : Fin (n - 1)) {F X b₁ b₂ : Matrix (Fin n) (Fin n) Q}
    {z₁ a₁ : Equiv.Perm (Fin n)} (hX : IsLowerUni X) (hF : F = X * permBlock z₁)
    (hb₁ : IsUpper b₁) (hb₂ : IsUpper b₂) (hF' : F = b₁ * permBlock a₁ * b₂) (p : ℕ)
    (hp₁ : (z₁.symm (letterLeft i)).val < p) (hp₂ : p ≤ (z₁.symm (letterRight i)).val)
    (hcount : countAbove z₁ p (letterLeft i) = countAbove a₁ p (letterLeft i)) (M : Q) :
    ∃ b : Matrix (Fin n) (Fin n) Q, InUpperBorel b ∧
      shear (letterLeft i) (letterRight i) M * F = F * b := by
  obtain ⟨y, hy0, hy⟩ := exists_prefix_vector_eq_single i hX hF hb₁ hb₂ hF' p hp₁ hcount
  have hrow := prefix_row_eq_zero i hX hF hb₁ hb₂ hF' p hp₂ hcount
  set L := letterLeft i
  set R := letterRight i
  let N : Matrix (Fin n) (Fin n) Q := fun t c => if p ≤ c.val then y t * M * F R c else 0
  refine ⟨1 + N, ⟨fun r c hcr => ?_, fun k => ?_⟩, ?_⟩
  · rw [Matrix.add_apply, Matrix.one_apply_ne hcr.ne', zero_add]
    change (if p ≤ c.val then y r * M * F R c else 0) = 0
    split_ifs with h
    · rw [hy0 r (le_trans h (le_of_lt hcr)), zero_mul, zero_mul]
    · rfl
  · rw [Matrix.add_apply, Matrix.one_apply_eq]
    change IsUnit (1 + if p ≤ k.val then y k * M * F R k else 0)
    split_ifs with h
    · rw [hy0 k h, zero_mul, zero_mul, add_zero]
      exact isUnit_one
    · rw [add_zero]
      exact isUnit_one
  · ext r c
    rw [shear, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
      Matrix.add_apply]
    congr 1
    rw [Matrix.mul_apply]
    change (single L R M * F) r c = ∑ t, F r t * (if p ≤ c.val then y t * M * F R c else 0)
    by_cases hc : p ≤ c.val
    · simp only [hc, ite_true]
      have hs : ∑ t, F r t * (y t * M * F R c) = (∑ t, F r t * y t) * (M * F R c) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by simp only [mul_assoc]
      rw [hs, hy r]
      by_cases hr : r = L
      · rw [hr, single_mul_apply_same, ite_eq_left rfl, one_mul]
      · rw [single_mul_apply_of_ne (h := hr), ite_eq_right hr, zero_mul]
    · simp only [hc, ite_false, mul_zero, Finset.sum_const_zero]
      by_cases hr : r = L
      · rw [hr, single_mul_apply_same, hrow c (by omega), mul_zero]
      · rw [single_mul_apply_of_ne (h := hr)]

end Counting
