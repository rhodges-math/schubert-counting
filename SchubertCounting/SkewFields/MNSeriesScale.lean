module

public import SchubertCounting.SkewFields.Constants

/-!
# Central rescaling of Malcev–Neumann series

A multiplicative character with central unit values multiplies the coefficient
of each word by the corresponding value of the character. Its inverse is
obtained from the inverse character and the support is preserved.
-/

@[expose] public section

namespace SkewFields.MNSeries

variable {G k D : Type*} [Group G] [LinearOrder G] [Field k] [DivisionRing D]

/-- Multiply each coefficient by the central weight of its group element. -/
def scale (φ : k →+* D) (χ : G →* kˣ) (f : MNSeries G D) : MNSeries G D :=
  ⟨fun g => φ (χ g) * f.coeff g, f.isPWO_support.mono fun g hg h0 =>
    Function.mem_support.mp hg (by rw [h0, mul_zero])⟩

/-- The coefficient at a word is scaled by its character value. -/
theorem coeff_scale (φ : k →+* D) (χ : G →* kˣ) (f : MNSeries G D) (g : G) :
    (scale φ χ f).coeff g = φ (χ g) * f.coeff g := rfl

/-- Multiplication by unit weights preserves the support of the series. -/
theorem support_scale (φ : k →+* D) (χ : G →* kˣ) (f : MNSeries G D) :
    Function.support (scale φ χ f).coeff = Function.support f.coeff := by
  ext g
  simp only [Function.mem_support, coeff_scale]
  have h : φ (χ g) ≠ 0 := by
    simpa only [map_zero] using φ.injective.ne (Units.ne_zero (χ g))
  exact ⟨fun hw h0 => hw (by rw [h0, mul_zero]), mul_ne_zero h⟩

variable [MulLeftMono G] [MulRightMono G]

/-- Rescaling by a character with central values is a ring homomorphism. -/
noncomputable def scaleHom (φ : k →+* D) (hφ : ∀ c x, Commute (φ c) x)
    (χ : G →* kˣ) : MNSeries G D →+* MNSeries G D where
  toFun := scale φ χ
  map_zero' := by ext g; simp [coeff_scale]
  map_add' f p := by ext g; simp [coeff_scale, mul_add]
  map_one' := by
    ext g
    simp only [coeff_scale, coeff_one]
    split_ifs with hg
    · subst g
      simp
    · simp
  map_mul' f p := by
    ext g
    rw [coeff_scale, coeff_mul, coeff_mul, mul_finsum' _ _ (finite_mulTerms f p g)]
    refine finsum_congr fun w => ?_
    have hχ : φ (χ g) = φ (χ w) * φ (χ (w⁻¹ * g)) := by
      rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    have hcomm := (hφ (χ (w⁻¹ * g)) (f.coeff w)).eq
    rw [hχ, coeff_scale, coeff_scale]
    simp only [mul_assoc]
    rw [← mul_assoc (φ (χ (w⁻¹ * g))) (f.coeff w), hcomm, mul_assoc]

/-- A rescaled monomial keeps its group element and changes only its coefficient. -/
theorem scaleHom_single (φ : k →+* D) (hφ : ∀ c x, Commute (φ c) x)
    (χ : G →* kˣ) (g : G) (x : D) :
    scaleHom φ hφ χ (single g x) = single g (φ (χ g) * x) := by
  ext w
  change (scale φ χ (single g x)).coeff w = _
  rw [coeff_scale, coeff_single, coeff_single]
  by_cases h : w = g <;> simp [h]

/-- Rescaling fixes the coefficient division ring. -/
theorem scaleHom_const (φ : k →+* D) (hφ : ∀ c x, Commute (φ c) x)
    (χ : G →* kˣ) (x : D) : scaleHom φ hφ χ (C x) = C x := by
  rw [C_apply, scaleHom_single]
  simp

/-- Rescaling a group monomial multiplies it by the associated constant. -/
theorem scaleHom_of (φ : k →+* D) (hφ : ∀ c x, Commute (φ c) x)
    (χ : G →* kˣ) (g : G) : scaleHom φ hφ χ (of g) = C (φ (χ g)) * of g := by
  rw [C_apply, of_apply, scaleHom_single, single_mul_single, one_mul, mul_one]

end SkewFields.MNSeries
