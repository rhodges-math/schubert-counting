module

public import SchubertCounting.FreeField.QuantumMatrices

/-! # Twists of Hahn series and eigenlines of Weyl conjugation

Two tools for equivariant rational matrices.

* A character `ψ` of the exponent group twists the coefficients of Hahn series,
  `Σ a_γ t^γ ↦ Σ ψ(γ) a_γ t^γ`; this is a ring endomorphism (`Counting.hahnTwist`). The two
  Kummer automorphisms multiplying `r^{1/h}` or `s^{1/h}` by a root of unity are such twists.
* Let `D = D^1 S^0` and `S = D^0 S^1` be the clock and shift Weyl monomials. A matrix `Z` with
  `D Z = χ(b) Z D` and `S Z = χ(-a) Z S` is a multiple of the Weyl monomial `D^a S^b`
  (`Counting.exists_eq_smul_weyl`). Conjugation by `D` and `S` thus singles out the lines of the
  cyclic algebra basis `P^a Q^b`.
-/

@[expose] public section

namespace Counting

open HahnSeries FreeField.QuantumMatrices

noncomputable section

section Twist

variable {Γ L : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [CommRing L]

/-- The twist `Σ a_γ t^γ ↦ Σ ψ(γ) a_γ t^γ` of Hahn series by a character `ψ` of the exponents. -/
def hahnTwist (ψ : AddChar Γ L) : HahnSeries Γ L →+* HahnSeries Γ L where
  toFun x :=
    { coeff := fun g => ψ g * x.coeff g
      isPWO_support' := x.isPWO_support.mono fun g hg => by
        rw [Function.mem_support] at hg
        rw [HahnSeries.mem_support]
        intro h
        exact hg (by rw [h, mul_zero]) }
  map_zero' := by ext g; simp
  map_one' := by
    ext g
    by_cases h : g = 0
    · simp [HahnSeries.coeff_one, h]
    · simp [HahnSeries.coeff_one, h]
  map_add' x y := by ext g; simp [mul_add]
  map_mul' x y := by
    ext g
    change ψ g * (x * y).coeff g = _
    rw [HahnSeries.coeff_mul, FreeField.HahnMatrix.coeff_mul_support_superset _ _ g x.support
      y.support x.isPWO_support y.isPWO_support, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      have h := (Finset.mem_antidiagonal.mp hij).2.2
      change ψ g * (x.coeff ij.1 * y.coeff ij.2) = ψ ij.1 * x.coeff ij.1 * (ψ ij.2 * y.coeff ij.2)
      rw [← h, AddChar.map_add_eq_mul]
      ring
    · intro g hg
      rw [HahnSeries.mem_support] at hg ⊢
      intro h
      exact hg (by change ψ g * x.coeff g = 0; rw [h, mul_zero])
    · intro g hg
      rw [HahnSeries.mem_support] at hg ⊢
      intro h
      exact hg (by change ψ g * y.coeff g = 0; rw [h, mul_zero])

/-- The coefficients of a twisted series. -/
@[simp]
theorem coeff_hahnTwist (ψ : AddChar Γ L) (x : HahnSeries Γ L) (g : Γ) :
    (hahnTwist ψ x).coeff g = ψ g * x.coeff g := rfl

/-- A twist fixes the constant series. -/
theorem hahnTwist_C (ψ : AddChar Γ L) (c : L) : hahnTwist ψ (C c) = C c := by
  ext g
  by_cases h : g = 0
  · subst h; simp
  · simp [h]

/-- A twist multiplies a monomial by the value of the character at its exponent. -/
theorem hahnTwist_single (ψ : AddChar Γ L) (g : Γ) (c : L) :
    hahnTwist ψ (single g c) = single g (ψ g * c) := by
  ext g'
  by_cases h : g' = g
  · subst h; simp
  · simp [h]

end Twist

section Weyl

variable {L : Type*} [Field L] {d : ℕ} [NeZero d] (χ : AddChar (ZMod d) L)

/-- Clock and Weyl monomials commute up to a root of unity: `D · D^a S^b = χ(b) D^a S^b · D`. -/
theorem weyl_clock_mul (a b : ZMod d) :
    weyl χ 1 0 * weyl χ a b = χ b • (weyl χ a b * weyl χ 1 0) := by
  rw [weyl_mul, weyl_mul, smul_smul, ← AddChar.map_add_eq_mul]
  have h : -a * 0 = b + -1 * b := by ring
  rw [h, add_comm (1 : ZMod d) a, zero_add, add_zero]

/-- Shift and Weyl monomials commute up to a root of unity: `S · D^a S^b = χ(-a) D^a S^b · S`. -/
theorem weyl_shift_mul (a b : ZMod d) :
    weyl χ 0 1 * weyl χ a b = χ (-a) • (weyl χ a b * weyl χ 0 1) := by
  rw [weyl_mul, weyl_mul, smul_smul, ← AddChar.map_add_eq_mul]
  have h : -a * 1 = -a + -0 * b := by ring
  rw [h, add_comm (1 : ZMod d) b, zero_add, add_zero]

omit [NeZero d] in
/-- Characters take nonzero values. -/
theorem weyl_char_ne_zero (x : ZMod d) : χ x ≠ 0 := by
  intro h
  have h1 := AddChar.map_zero_eq_one χ
  rw [← add_neg_cancel x, AddChar.map_add_eq_mul, h, zero_mul] at h1
  exact zero_ne_one h1

variable {χ}

/-- Left multiplication by the clock `D` scales row `i` by `χ(i)`. -/
theorem clock_mul_apply (Z : Matrix (ZMod d) (ZMod d) L) (i k : ZMod d) :
    (weyl χ 1 0 * Z) i k = χ i * Z i k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [weyl]
  · intro l _ hl
    simp [weyl, Ne.symm hl]
  · simp

/-- Right multiplication by the clock `D` scales column `k` by `χ(k)`. -/
theorem mul_clock_apply (Z : Matrix (ZMod d) (ZMod d) L) (i k : ZMod d) :
    (Z * weyl χ 1 0) i k = Z i k * χ k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [weyl]
  · intro l _ hl
    simp [weyl, hl]
  · simp

/-- Left multiplication by the shift `S` moves row `i - 1` to row `i`. -/
theorem shift_mul_apply (Z : Matrix (ZMod d) (ZMod d) L) (i k : ZMod d) :
    (weyl χ 0 1 * Z) i k = Z (i - 1) k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i - 1)]
  · simp [weyl]
  · intro l _ hl
    have : i ≠ l + 1 := fun h => hl (by rw [h]; ring)
    simp [weyl, this]
  · simp

/-- Right multiplication by the shift `S` moves column `k + 1` to column `k`. -/
theorem mul_shift_apply (Z : Matrix (ZMod d) (ZMod d) L) (i k : ZMod d) :
    (Z * weyl χ 0 1) i k = Z i (k + 1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (k + 1)]
  · simp [weyl]
  · intro l _ hl
    simp [weyl, hl]
  · simp

/-- A matrix commuting with the clock and the shift up to the characters of `(a, b)` is a
multiple of the Weyl monomial `D^a S^b`. -/
theorem exists_eq_smul_weyl (hχ : χ.IsPrimitive) {Z : Matrix (ZMod d) (ZMod d) L} {a b : ZMod d}
    (hD : weyl χ 1 0 * Z = χ b • (Z * weyl χ 1 0))
    (hS : weyl χ 0 1 * Z = χ (-a) • (Z * weyl χ 0 1)) :
    ∃ c : L, Z = c • weyl χ a b := by
  -- entries off the `b`-th cyclic diagonal vanish
  have hoff : ∀ i k, i ≠ k + b → Z i k = 0 := by
    intro i k hik
    have h := congrFun (congrFun hD i) k
    rw [clock_mul_apply, Matrix.smul_apply, mul_clock_apply, smul_eq_mul] at h
    have hne : χ i ≠ χ b * χ k := by
      rw [← AddChar.map_add_eq_mul]
      intro he
      have h1 : χ (i - (b + k)) = 1 := by
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, he, AddChar.map_neg_eq_inv,
          mul_inv_cancel₀ (weyl_char_ne_zero χ _)]
      rw [hχ.zmod_char_eq_one_iff d, sub_eq_zero, add_comm] at h1
      exact hik h1
    have h2 : Z i k * (χ i - χ b * χ k) = 0 := by rw [mul_sub]; linear_combination h
    exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hne)
  -- the normalized diagonal entries are invariant under the shift
  let f : ZMod d → L := fun k => Z (k + b) k * χ (-(a * (k + b)))
  have hstep : ∀ k, f (k + 1) = f k := by
    intro k
    have h := congrFun (congrFun hS (k + 1 + b)) k
    rw [shift_mul_apply, Matrix.smul_apply, mul_shift_apply, smul_eq_mul] at h
    have e1 : k + 1 + b - 1 = k + b := by ring
    rw [e1] at h
    show Z (k + 1 + b) (k + 1) * χ (-(a * (k + 1 + b))) = Z (k + b) k * χ (-(a * (k + b)))
    rw [h, mul_comm (χ (-a)), mul_assoc, ← AddChar.map_add_eq_mul,
      show -(a * (k + 1 + b)) = -a + -(a * (k + b)) by ring]
  have hconst : ∀ n : ℕ, f n = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  refine ⟨f 0, ?_⟩
  ext i k
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hik : i = k + b
  · subst hik
    have hk : f k = f 0 := by rw [← ZMod.natCast_zmod_val k]; exact hconst _
    have hw : weyl χ a b (k + b) k = χ (a * (k + b)) := by simp [weyl]
    rw [hw, ← hk]
    simp only [f, mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
      mul_one]
  · simp [weyl, hik, hoff i k hik]

end Weyl

end

end Counting
