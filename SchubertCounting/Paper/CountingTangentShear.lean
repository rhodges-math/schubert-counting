module

public import SchubertCounting.Paper.CountingFormsAlternating

/-!
# The tensor of an adjacent shear

For the shear `g = I + E_{cp}(q)` (`c ≠ p`), `altForm_shear_apply` computes the entries of
`π_g` from the alternating form of the tensor. When the root is adjacent, `c = p + 1`, this gives
(`altForm_shear`)
`π_g η = E_{cp}(η_{cc} q - q η_{pp}) + E_{pp}(η_{pc} q) - E_{cc}(q η_{pc})`.
With `S(v) = E_{cp}(v q)`, `L(l) = g diag(l)` and `ρ(l) = l_c - Ad_q(l_p)`, whose adjoints are
`S* η = q η_{pc}`, `L* η = diag(η g)` and `ρ* m = (m at c, -Ad_{q⁻¹}(m) at p)`, the right side is
`S ρ L* η - L ρ* S* η` (`altForm_shear_eq`), the formula used for the tensor of a chart.
-/

@[expose] public section

namespace Counting

open Matrix

variable {α : Type*} [Ring α] {n : ℕ}

/-- The entries of the shear `I + E_{cp}(q)`. -/
theorem shear_entry (c p : Fin n) (q : α) (i l : Fin n) :
    (1 + single c p q : Matrix (Fin n) (Fin n) α) i l =
      (if i = l then 1 else 0) + if c = i ∧ p = l then q else 0 := by
  simp [Matrix.one_apply, single_apply]

/-- The entries of `π_g` for a shear `g = I + E_{cp}(q)`, from the alternating form. -/
theorem altForm_shear_apply (c p : Fin n) (q : α) (η : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    altForm (1 + single c p q) η i j =
      (if j = p then (sgnDiff i c + sgnDiff p i) • (η i c * q) else 0) +
      (if i = c then (sgnDiff c j + sgnDiff j p) • (q * η p j) else 0) := by
  rw [altForm_apply]
  simp only [shear_entry, add_mul, mul_add, smul_add, Finset.sum_add_distrib, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero, smul_ite, smul_zero]
  have hs : ∀ a b : Fin n, sgnDiff a b + sgnDiff b a = 0 := fun a b => by
    rw [sgnDiff_swap a b, neg_add_cancel]
  have h0 : ∀ a : Fin n, sgnDiff a a = 0 := fun a => by simp [sgnDiff]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hci : c = i <;> by_cases hpj : p = j
  · subst hci hpj
    simp only [h0, add_zero, zero_add, zero_smul, ite_true, hs]
    rw [add_comm]
  · subst hci
    simp [hs, hpj, Ne.symm hpj]
  · subst hpj
    simp [hs, hci, Ne.symm hci]
  · simp [hs, hci, Ne.symm hci, hpj, Ne.symm hpj]

/-- The coefficient in the column `p` for an adjacent root `c = p + 1`. -/
theorem sgnDiff_adj_left {c p : Fin n} (hadj : (c : ℕ) = p + 1) (i : Fin n) :
    sgnDiff i c + sgnDiff p i = if i = p ∨ i = c then 1 else 0 := by
  split_ifs with hx
  · obtain h | h := hx
    · rw [h, sgnDiff_of_lt (i := p) (k := c) (Fin.lt_def.mpr (by omega))]
      simp [sgnDiff]
    · rw [h, sgnDiff_of_lt (i := p) (k := c) (Fin.lt_def.mpr (by omega))]
      simp [sgnDiff]
  · have hp : (i : ℕ) ≠ p := fun e => hx (Or.inl (Fin.ext e))
    have hc : (i : ℕ) ≠ c := fun e => hx (Or.inr (Fin.ext e))
    rcases Nat.lt_or_gt_of_ne hp with h | h
    · rw [sgnDiff_of_lt (i := i) (k := c) (Fin.lt_def.mpr (by omega)),
        sgnDiff_of_gt (i := p) (k := i) (Fin.lt_def.mpr h)]
      norm_num
    · rw [sgnDiff_of_gt (i := i) (k := c) (Fin.lt_def.mpr (by omega)),
        sgnDiff_of_lt (i := p) (k := i) (Fin.lt_def.mpr h)]
      norm_num

/-- The coefficient in the row `c` for an adjacent root `c = p + 1`. -/
theorem sgnDiff_adj_right {c p : Fin n} (hadj : (c : ℕ) = p + 1) (j : Fin n) :
    sgnDiff c j + sgnDiff j p = if j = p ∨ j = c then -1 else 0 := by
  rw [sgnDiff_swap c j, sgnDiff_swap j p, ← neg_add, sgnDiff_adj_left hadj]
  split_ifs <;> rfl

/-- **The tensor of an adjacent shear**: for `g = I + E_{cp}(q)` with
`c = p + 1`, `π_g η = E_{cp}(η_{cc} q - q η_{pp}) + E_{pp}(η_{pc} q) - E_{cc}(q η_{pc})`. -/
theorem altForm_shear {c p : Fin n} (hadj : (c : ℕ) = p + 1) (q : α)
    (η : Matrix (Fin n) (Fin n) α) :
    altForm (1 + single c p q) η =
      single c p (η c c * q - q * η p p) + single p p (η p c * q) - single c c (q * η p c) := by
  have hcp : c ≠ p := fun e => by rw [e] at hadj; omega
  ext i j
  rw [altForm_shear_apply, sgnDiff_adj_left hadj, sgnDiff_adj_right hadj]
  simp only [Matrix.sub_apply, Matrix.add_apply, single_apply]
  by_cases hi : i = c <;> by_cases hj : j = p
  · rw [hi, hj]
    simp [hcp, Ne.symm hcp, sub_eq_add_neg]
  · rw [hi]
    by_cases hjc : j = c
    · rw [hjc]
      simp [hcp, Ne.symm hcp]
    · simp [hj, hjc, Ne.symm hj, Ne.symm hjc]
  · rw [hj]
    by_cases hip : i = p
    · rw [hip]
      simp [hcp, Ne.symm hcp]
    · simp [hi, hip, Ne.symm hi, Ne.symm hip]
  · simp [hi, hj, Ne.symm hi, Ne.symm hj]

/-- Right multiplication by `E_{cp}(q)`. -/
theorem mul_single_entry (η : Matrix (Fin n) (Fin n) α) (c p : Fin n) (q : α) (i j : Fin n) :
    (η * single c p q) i j = if p = j then η i c * q else 0 := by
  simp [Matrix.mul_apply, single_apply, ite_and]

/-- Left multiplication by `E_{cp}(q)`. -/
theorem single_mul_entry (M : Matrix (Fin n) (Fin n) α) (c p : Fin n) (q : α) (i j : Fin n) :
    (single c p q * M) i j = if c = i then q * M p j else 0 := by
  simp [Matrix.mul_apply, single_apply, ite_and]

/-- **The prepend-shear identity.** For `g = I + E_{cp}(q)` with
`c = p + 1` and `q` invertible (inverse `q'`), `π_g = S ρ L* - L ρ* S*`, where
`S(v) = E_{cp}(v q)`, `L(l) = g diag(l)`, `ρ(l) = l_c - Ad_q(l_p)`, and
`S* η = q η_{pc}`, `L* η = diag(η g)`, `ρ* m = E_c(m) - E_p(Ad_{q⁻¹} m)`. -/
theorem altForm_shear_eq {c p : Fin n} (hadj : (c : ℕ) = p + 1) {q q' : α} (hq : q' * q = 1)
    (η : Matrix (Fin n) (Fin n) α) :
    altForm (1 + single c p q) η =
      single c p (((η * (1 + single c p q)) c c -
          q * (η * (1 + single c p q)) p p * q') * q) -
        (1 + single c p q) *
          diagonal (Pi.single c (q * η p c) - Pi.single p (q' * (q * η p c) * q)) := by
  have hcp : c ≠ p := fun e => by rw [e] at hadj; omega
  rw [altForm_shear hadj]
  have e1 : (η * (1 + single c p q)) c c = η c c := by
    simp [Matrix.mul_add, mul_single_entry, Ne.symm hcp]
  have e2 : (η * (1 + single c p q)) p p = η p p + η p c * q := by
    simp [Matrix.mul_add]
  have e3 : q' * (q * η p c) * q = η p c * q := by
    rw [← _root_.mul_assoc, hq, _root_.one_mul]
  rw [e1, e2, e3]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.add_mul, Matrix.one_mul, single_mul_entry,
    diagonal_apply, single_apply, Pi.sub_apply, Pi.single_apply]
  by_cases hi : i = c <;> by_cases hj : j = p
  · rw [hi, hj]
    simp only [hcp, Ne.symm hcp, and_true, ite_true, and_false, ite_false, sub_zero, add_zero,
      zero_add]
    simp only [sub_mul, mul_add, add_mul, mul_sub, _root_.mul_assoc, hq, _root_.mul_one, mul_zero]
    abel
  · rw [hi]
    by_cases hjc : j = c
    · rw [hjc]
      simp [hcp, Ne.symm hcp]
    · simp [Ne.symm hj, Ne.symm hjc]
  · rw [hj]
    by_cases hip : i = p
    · rw [hip]
      simp [hcp, Ne.symm hcp]
    · simp [hip, Ne.symm hi, Ne.symm hip]
  · simp only [Ne.symm hi, Ne.symm hj, false_and, and_false, ite_false, add_zero, sub_self]
    by_cases hij : i = j
    · rw [hij] at hi ⊢
      simp [hi, hj]
    · simp [hij]

end Counting
