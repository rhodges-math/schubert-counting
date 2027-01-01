module

public import SchubertCounting.SkewFields.MNSeries
public import Mathlib.Tactic.Group

/-! # Malcev–Neumann series: the ring structure

Let `G` be a group with a two-sided invariant total order. The coefficient of `a` in the product
of two series `f`, `g ∈ R((G))` is the sum of `f(x) g(y)` over the factorizations `a = x y`:
`∑ᶠ x, f x * g (x⁻¹ * a)`. The sum is finite and the support of the product is well ordered
by `SkewFields.finite_factorizations` and `SkewFields.isPWO_mul`. Associativity uses the finiteness
of the factorizations into three factors.

Main results: `SkewFields.MNSeries.instRing`, the ring `R((G))`; `SkewFields.MNSeries.C`, the
constants; `SkewFields.MNSeries.of`, the group elements as monomials.
-/

@[expose] public section

noncomputable section

namespace SkewFields

namespace MNSeries

open Set Function Pointwise

variable {G R : Type*} [Group G] [LinearOrder G] [Ring R]

/-- The series `1`: the single term `1` at the identity. -/
instance : One (MNSeries G R) := ⟨single 1 1⟩

/-- The series `1` is the single term `1` at the identity. -/
theorem one_def : (1 : MNSeries G R) = single 1 1 := rfl

/-- The coefficients of `1`. -/
theorem coeff_one (a : G) : (1 : MNSeries G R).coeff a = if a = 1 then 1 else 0 :=
  coeff_single 1 1 a

/-- The coefficient of `1` at the identity is `1`. -/
@[simp] theorem coeff_one_one : (1 : MNSeries G R).coeff 1 = 1 := coeff_single_same 1 1

variable [MulLeftMono G] [MulRightMono G]

/-- The terms of the product coefficient at `a` have finite support. -/
theorem finite_mulTerms (f g : MNSeries G R) (a : G) :
    (support fun x => f.coeff x * g.coeff (x⁻¹ * a)).Finite :=
  (finite_factorizations f.isPWO_support g.isPWO_support a).subset fun _ hx =>
    ⟨left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

omit [MulLeftMono G] [MulRightMono G] in
/-- The support of the product coefficients lies in the product of the supports. -/
theorem support_mulCoeff_subset (f g : MNSeries G R) :
    support (fun a => ∑ᶠ x, f.coeff x * g.coeff (x⁻¹ * a)) ⊆
      support f.coeff * support g.coeff := by
  intro a ha
  obtain ⟨x, hx⟩ : ∃ x, f.coeff x * g.coeff (x⁻¹ * a) ≠ 0 := by
    by_contra h
    exact ha (finsum_eq_zero_of_forall_eq_zero fun x => not_not.mp fun hx => h ⟨x, hx⟩)
  exact ⟨x, left_ne_zero_of_mul hx, x⁻¹ * a, right_ne_zero_of_mul hx, by group⟩

/-- The product of series: the coefficient at `a` is `∑ᶠ x, f x * g (x⁻¹ * a)`. -/
instance : Mul (MNSeries G R) :=
  ⟨fun f g => ⟨fun a => ∑ᶠ x, f.coeff x * g.coeff (x⁻¹ * a),
    (isPWO_mul f.isPWO_support g.isPWO_support).mono (support_mulCoeff_subset f g)⟩⟩

/-- The product coefficient: the sum over factorizations `a = x (x⁻¹ a)`. -/
theorem coeff_mul (f g : MNSeries G R) (a : G) :
    (f * g).coeff a = ∑ᶠ x, f.coeff x * g.coeff (x⁻¹ * a) := rfl

/-- The product coefficient, summed over the right factor. -/
theorem coeff_mul_right (f g : MNSeries G R) (a : G) :
    (f * g).coeff a = ∑ᶠ y, f.coeff (a * y⁻¹) * g.coeff y := by
  rw [coeff_mul]
  let e : G ≃ G :=
    ⟨fun y => a * y⁻¹, fun x => x⁻¹ * a, fun y => by group, fun x => by group⟩
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun y => ?_
  simp only [e, Equiv.coe_fn_mk, mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- The support of a product lies in the product of the supports. -/
theorem support_mul_subset (f g : MNSeries G R) :
    support (f * g).coeff ⊆ support f.coeff * support g.coeff :=
  support_mulCoeff_subset f g

/-- Left multiplication by a single term `r [g]` shifts the coefficients by `g` and scales them by
`r`. -/
theorem coeff_single_mul (g : G) (r : R) (f : MNSeries G R) (a : G) :
    (single g r * f).coeff a = r * f.coeff (g⁻¹ * a) := by
  rw [coeff_mul, finsum_eq_single _ g fun x hx => by rw [coeff_single_of_ne _ hx, zero_mul]]
  simp

/-- Right multiplication by a single term `r [g]` shifts the coefficients by `g` and scales them by
`r`. -/
theorem coeff_mul_single (f : MNSeries G R) (g : G) (r : R) (a : G) :
    (f * single g r).coeff a = f.coeff (a * g⁻¹) * r := by
  rw [coeff_mul, finsum_eq_single _ (a * g⁻¹) fun x hx => by
    rw [coeff_single_of_ne, mul_zero]
    intro h
    exact hx (by rw [← h]; group)]
  simp

/-- The product of two single terms is a single term. -/
theorem single_mul_single (g h : G) (r s : R) :
    single g r * single h s = single (g * h) (r * s) := by
  ext a
  rw [coeff_single_mul, coeff_single, coeff_single]
  by_cases ha : a = g * h
  · subst ha; simp
  · have : g⁻¹ * a ≠ h := fun h' => ha (by rw [← h']; group)
    simp [ha, this]

/-- Multiplication of Malcev–Neumann series is associative. -/
theorem mul_assoc' (f g h : MNSeries G R) : f * g * h = f * (g * h) := by
  ext a
  simp only [coeff_mul]
  have e₁ : ∀ y, (∑ᶠ x, f.coeff x * g.coeff (x⁻¹ * y)) * h.coeff (y⁻¹ * a) =
      ∑ᶠ x, f.coeff x * g.coeff (x⁻¹ * y) * h.coeff (y⁻¹ * a) := fun y =>
    finsum_mul' _ _ (finite_mulTerms f g y)
  have e₂ : ∀ x, f.coeff x * ∑ᶠ z, g.coeff z * h.coeff (z⁻¹ * (x⁻¹ * a)) =
      ∑ᶠ y, f.coeff x * g.coeff (x⁻¹ * y) * h.coeff (y⁻¹ * a) := fun x => by
    rw [mul_finsum' _ _ (finite_mulTerms g h (x⁻¹ * a)),
      ← finsum_comp_equiv (Equiv.mulLeft x⁻¹)]
    refine finsum_congr fun y => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  simp_rw [e₁, e₂]
  refine (finsum_comm_of_finite (fun x y => f.coeff x * g.coeff (x⁻¹ * y) * h.coeff (y⁻¹ * a))
    ?_).symm
  refine finite_of_fibers (t := {y | y ∈ support f.coeff * support g.coeff ∧
      y⁻¹ * a ∈ support h.coeff})
    (finite_factorizations (isPWO_mul f.isPWO_support g.isPWO_support) h.isPWO_support a)
    (u := fun y => {x | x ∈ support f.coeff ∧ x⁻¹ * y ∈ support g.coeff})
    (fun y _ => finite_factorizations f.isPWO_support g.isPWO_support y) ?_
  rintro ⟨x, y⟩ hxy
  simp only [mem_support, uncurry_apply_pair] at hxy
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hxy)
  have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hxy)
  have h₃ := right_ne_zero_of_mul hxy
  exact ⟨⟨⟨x, h₁, x⁻¹ * y, h₂, by group⟩, h₃⟩, h₁, h₂⟩

/-- Multiplication of series distributes over addition on the left. -/
theorem left_distrib' (f g h : MNSeries G R) : f * (g + h) = f * g + f * h := by
  ext a
  simp only [coeff_mul, coeff_add, mul_add]
  exact finsum_add_distrib (finite_mulTerms f g a) (finite_mulTerms f h a)

/-- Multiplication of series distributes over addition on the right. -/
theorem right_distrib' (f g h : MNSeries G R) : (f + g) * h = f * h + g * h := by
  ext a
  simp only [coeff_mul, coeff_add, add_mul]
  exact finsum_add_distrib (finite_mulTerms f h a) (finite_mulTerms g h a)

/-- The unit series is a left identity for multiplication. -/
theorem one_mul' (f : MNSeries G R) : 1 * f = f := by
  ext a; rw [one_def, coeff_single_mul]; simp

/-- The unit series is a right identity for multiplication. -/
theorem mul_one' (f : MNSeries G R) : f * 1 = f := by
  ext a; rw [one_def, coeff_mul_single]; simp

/-- Malcev–Neumann series form a ring. -/
instance instRing : Ring (MNSeries G R) where
  __ := (inferInstance : AddCommGroup (MNSeries G R))
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  zero_mul f := by ext a; simp [coeff_mul]
  mul_zero f := by ext a; simp [coeff_mul]
  left_distrib := left_distrib'
  right_distrib := right_distrib'

/-- The constant series, as a ring homomorphism `R →+* R((G))`. -/
def C : R →+* MNSeries G R where
  toFun r := single 1 r
  map_one' := rfl
  map_mul' r s := by rw [single_mul_single, one_mul]
  map_zero' := single_zero 1
  map_add' r s := single_add 1 r s

/-- The constant series `C r` is the single term `r` at the identity. -/
theorem C_apply (r : R) : C r = single (1 : G) r := rfl

/-- The group elements as monomials, a multiplicative homomorphism `G →* R((G))`. -/
def of : G →* MNSeries G R where
  toFun g := single g 1
  map_one' := rfl
  map_mul' g h := by rw [single_mul_single, one_mul]

/-- The series of a group element is the single term `1` at it. -/
theorem of_apply (g : G) : (of g : MNSeries G R) = single g 1 := rfl

/-- Left multiplication by the series of `g` shifts the coefficients by `g`. -/
theorem coeff_of_mul (g : G) (f : MNSeries G R) (a : G) :
    (of g * f).coeff a = f.coeff (g⁻¹ * a) := by
  rw [of_apply, coeff_single_mul, one_mul]

/-- Right multiplication by the series of `g` shifts the coefficients by `g`. -/
theorem coeff_mul_of (f : MNSeries G R) (g : G) (a : G) :
    (f * of g).coeff a = f.coeff (a * g⁻¹) := by
  rw [of_apply, coeff_mul_single, mul_one]

end MNSeries

end SkewFields

end
