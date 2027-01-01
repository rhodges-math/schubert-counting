module

public import SchubertCounting.SkewFields.TightClosure

/-! # Coefficients at a primary value

For costs `a`, the primary value of a group element `g` is `ρ_a(g)`
(`SkewFields.cval`). The coefficient of a series `f ∈ k((F))` at primary value `d` is the sum of
the terms of `f` on group elements of value `d` (`SkewFields.valPart`); it is additive in `f`.

A series is *homogeneous* of value `c` if it is supported on elements of value `c`
(`SkewFields.IsHomog`), and *above* `c` if it is supported on elements of value at least `c`
(`SkewFields.IsAbove`). Since `ρ_a` is a homomorphism, multiplying by a homogeneous series of
value `c` shifts values by `c` (`SkewFields.valPart_mul_left`, `SkewFields.valPart_mul_right`).
-/

@[expose] public section

namespace SkewFields

open MNSeries Function

variable {k ι : Type*} [Field k] [LinearOrder ι] [WellFoundedLT ι] {a : ι → ℤ}

variable (a) in
/-- The primary value `ρ_a(g)` of a group element at costs `a`. -/
def cval (g : CostGroup ι a) : ℤ := rho a (CostGroup.toFreeGroup g)

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- The primary value is additive. -/
theorem cval_mul (g h : CostGroup ι a) : cval a (g * h) = cval a g + cval a h := by
  rw [cval, map_mul, rho_mul]; rfl

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- The identity has primary value zero. -/
theorem cval_one : cval a (1 : CostGroup ι a) = 0 := by
  simp [cval, rho]

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- `ρ(g⁻¹) = -ρ(g)`. -/
theorem cval_inv (g : CostGroup ι a) : cval a g⁻¹ = -cval a g := by
  have := cval_mul g⁻¹ g
  rw [inv_mul_cancel, cval_one] at this
  omega

omit [LinearOrder ι] [WellFoundedLT ι] in
/-- The primary value of the product of a word. -/
theorem cval_wordElt (w : List (ι × Bool)) : cval a (wordElt a w) = rho a (FreeGroup.mk w) := rfl

variable (a) in
/-- The coefficient at primary value `d`: the terms on group elements of value `d`. -/
def valPart (d : ℤ) : SeriesField k ι a →+ SeriesField k ι a where
  toFun f := ⟨fun g => if cval a g = d then f.coeff g else 0,
    f.isPWO_support.mono fun g hg h0 => hg (by simp [h0])⟩
  map_zero' := by ext g; simp
  map_add' f g := by ext x; simp only [coeff_add]; split_ifs <;> simp

/-- The coefficients of `f_d`. -/
theorem coeff_valPart (d : ℤ) (f : SeriesField k ι a) (g : CostGroup ι a) :
    (valPart a d f).coeff g = if cval a g = d then f.coeff g else 0 := rfl

/-- `f` is homogeneous of value `c`: supported on group elements of value `c`. -/
def IsHomog (c : ℤ) (f : SeriesField k ι a) : Prop := ∀ g, f.coeff g ≠ 0 → cval a g = c

/-- `f` lies above `c`: supported on group elements of value at least `c`. -/
def IsAbove (c : ℤ) (f : SeriesField k ι a) : Prop := ∀ g, f.coeff g ≠ 0 → c ≤ cval a g

/-- A homogeneous series of value `c` lies above `c`. -/
theorem IsHomog.isAbove {c : ℤ} {f : SeriesField k ι a} (h : IsHomog c f) : IsAbove c f :=
  fun g hg => (h g hg).ge

/-- The parts of a homogeneous series. -/
theorem valPart_of_isHomog {c d : ℤ} {f : SeriesField k ι a} (h : IsHomog c f) :
    valPart a d f = if c = d then f else 0 := by
  ext g
  rw [coeff_valPart]
  by_cases hg : f.coeff g = 0
  · split_ifs <;> simp [hg]
  · have := h g hg
    split_ifs <;> simp_all

/-- A series above `c` has no part at values below `c`. -/
theorem valPart_eq_zero_of_isAbove {c d : ℤ} {f : SeriesField k ι a} (h : IsAbove c f)
    (hd : d < c) : valPart a d f = 0 := by
  ext g
  rw [coeff_valPart, coeff_zero]
  split_ifs with h1
  · by_contra h2
    have := h g h2
    omega
  · rfl

/-- Zero lies above every value. -/
theorem isAbove_zero (c : ℤ) : IsAbove c (0 : SeriesField k ι a) := fun g hg => by simp at hg

/-- Sums of series above `c` lie above `c`. -/
theorem IsAbove.add {c : ℤ} {f g : SeriesField k ι a} (hf : IsAbove c f) (hg : IsAbove c g) :
    IsAbove c (f + g) := fun x hx => by
  rw [coeff_add] at hx
  by_cases h : f.coeff x = 0
  · rw [h, zero_add] at hx; exact hg x hx
  · exact hf x h

/-- A series above `c` lies above every `c' ≤ c`. -/
theorem IsAbove.mono {c c' : ℤ} {f : SeriesField k ι a} (hf : IsAbove c f) (h : c' ≤ c) :
    IsAbove c' f := fun x hx => h.trans (hf x hx)

/-- Finite sums of series above `c` lie above `c`. -/
theorem isAbove_sum {α : Type*} (s : Finset α) {c : ℤ} {f : α → SeriesField k ι a}
    (h : ∀ x ∈ s, IsAbove c (f x)) : IsAbove c (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAbove_zero c
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

/-- A term of a product comes from a term of each factor. -/
theorem exists_of_coeff_mul_ne_zero {f g : SeriesField k ι a} {x : CostGroup ι a}
    (hx : (f * g).coeff x ≠ 0) : ∃ y z, f.coeff y ≠ 0 ∧ g.coeff z ≠ 0 ∧ y * z = x := by
  obtain ⟨y, hy, z, hz, e⟩ := Set.mem_mul.1 (support_mul_subset f g hx)
  exact ⟨y, z, hy, hz, e⟩

/-- Products of homogeneous series are homogeneous, values adding. -/
theorem IsHomog.mul {c c' : ℤ} {f g : SeriesField k ι a} (hf : IsHomog c f) (hg : IsHomog c' g) :
    IsHomog (c + c') (f * g) := fun x hx => by
  obtain ⟨y, z, hy, hz, rfl⟩ := exists_of_coeff_mul_ne_zero hx
  rw [cval_mul, hf y hy, hg z hz]

/-- Products of series above `c` and `c'` lie above `c + c'`. -/
theorem IsAbove.mul {c c' : ℤ} {f g : SeriesField k ι a} (hf : IsAbove c f) (hg : IsAbove c' g) :
    IsAbove (c + c') (f * g) := fun x hx => by
  obtain ⟨y, z, hy, hz, rfl⟩ := exists_of_coeff_mul_ne_zero hx
  rw [cval_mul]
  exact add_le_add (hf y hy) (hg z hz)

/-- Constants are homogeneous of value zero. -/
theorem isHomog_C (c : k) : IsHomog 0 (C c : SeriesField k ι a) := fun g hg => by
  rw [C_apply, coeff_single] at hg
  split_ifs at hg with h
  · rw [h, cval_one]
  · exact absurd rfl hg

/-- The monomial `[g]` is homogeneous of value `ρ(g)`. -/
theorem isHomog_of (g : CostGroup ι a) : IsHomog (cval a g) (of g : SeriesField k ι a) :=
  fun x hx => by
    rw [of_apply, coeff_single] at hx
    split_ifs at hx with h
    · rw [h]
    · exact absurd rfl hx

/-- Multiplying on the left by a homogeneous series of value `c` shifts values by `c`. -/
theorem valPart_mul_left {c : ℤ} (d : ℤ) {f : SeriesField k ι a} (hf : IsHomog c f)
    (g : SeriesField k ι a) : valPart a d (f * g) = f * valPart a (d - c) g := by
  ext x
  rw [coeff_valPart, coeff_mul, coeff_mul]
  split_ifs with hx
  · refine finsum_congr fun y => ?_
    rw [coeff_valPart]
    by_cases hy : f.coeff y = 0
    · rw [hy, zero_mul, zero_mul]
    · have e : cval a (y⁻¹ * x) = d - c := by rw [cval_mul, cval_inv, hf y hy, hx]; ring
      rw [ite_eq_left e]
  · symm
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    rw [coeff_valPart]
    by_cases hy : f.coeff y = 0
    · rw [hy, zero_mul]
    · have e : cval a (y⁻¹ * x) ≠ d - c := by rw [cval_mul, cval_inv, hf y hy]; omega
      rw [ite_eq_right e, mul_zero]

/-- Multiplying on the right by a homogeneous series of value `c` shifts values by `c`. -/
theorem valPart_mul_right {c : ℤ} (d : ℤ) (f : SeriesField k ι a) {g : SeriesField k ι a}
    (hg : IsHomog c g) : valPart a d (f * g) = valPart a (d - c) f * g := by
  ext x
  rw [coeff_valPart, coeff_mul_right, coeff_mul_right]
  split_ifs with hx
  · refine finsum_congr fun y => ?_
    rw [coeff_valPart]
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero, mul_zero]
    · have e : cval a (x * y⁻¹) = d - c := by rw [cval_mul, cval_inv, hg y hy, hx]; ring
      rw [ite_eq_left e]
  · symm
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    rw [coeff_valPart]
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have e : cval a (x * y⁻¹) ≠ d - c := by rw [cval_mul, cval_inv, hg y hy]; omega
      rw [ite_eq_right e, zero_mul]

end SkewFields
