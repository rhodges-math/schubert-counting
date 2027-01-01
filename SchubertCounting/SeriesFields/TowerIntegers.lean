module

public import SchubertCounting.SeriesFields.TowerValuation

/-!
# The valuation ring of `𝔽` and the residue map

An element of `IterPuiseux (n + 1)` is integral when it has no negative outer exponents and its
coefficient at outer exponent `0` is integral in `IterPuiseux n`. Reduction at the outer exponent,
`f ↦ coefficient of s⁰`, is a ring homomorphism from the integral elements of
`IterPuiseux (n + 1)` to those of `IterPuiseux n`; composing these reductions gives the residue
map to `ℂ`. We show that the integral elements are exactly those of nonnegative value.
-/

@[expose] public section

namespace SeriesFields

open HahnSeries

section Hahn

variable {R : Type*} [Field R]

private theorem withTop_add_pos {a b : WithTop ℚ} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe b =>
      have ha' : (0 : ℚ) ≤ a := by exact_mod_cast ha
      have hb' : (0 : ℚ) < b := by exact_mod_cast hb
      exact_mod_cast add_pos_of_nonneg_of_pos ha' hb'

/-- For series without negative exponents, the coefficient at `0` of a product is the product of
the coefficients at `0`. -/
theorem coeff_zero_mul_of_nonneg {x y : HahnSeries ℚ R} (hx : 0 ≤ x.orderTop)
    (hy : 0 ≤ y.orderTop) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  have hxy : 0 ≤ (x * y).orderTop := (add_nonneg hx hy).trans orderTop_add_le_mul
  by_cases hx0 : x.coeff 0 = 0
  · have hpos : 0 < x.orderTop := lt_of_le_of_ne hx fun h => coeff_orderTop_ne h.symm hx0
    rw [hx0, zero_mul]
    exact coeff_eq_zero_of_lt_orderTop
      ((add_comm y.orderTop x.orderTop ▸ withTop_add_pos hy hpos).trans_le orderTop_add_le_mul)
  by_cases hy0 : y.coeff 0 = 0
  · have hpos : 0 < y.orderTop := lt_of_le_of_ne hy fun h => coeff_orderTop_ne h.symm hy0
    rw [hy0, mul_zero]
    exact coeff_eq_zero_of_lt_orderTop
      ((withTop_add_pos hx hpos).trans_le orderTop_add_le_mul)
  have ox : x.order = 0 := by
    have := order_le_of_coeff_ne_zero hx0
    refine le_antisymm this ?_
    have hne : x ≠ 0 := ne_zero_of_coeff_ne_zero hx0
    rw [← order_eq_orderTop_of_ne_zero hne] at hx
    exact_mod_cast hx
  have oy : y.order = 0 := by
    have := order_le_of_coeff_ne_zero hy0
    refine le_antisymm this ?_
    have hne : y ≠ 0 := ne_zero_of_coeff_ne_zero hy0
    rw [← order_eq_orderTop_of_ne_zero hne] at hy
    exact_mod_cast hy
  have := coeff_mul_order_add_order x y
  rw [ox, oy, add_zero, leadingCoeff_eq, leadingCoeff_eq, ox, oy] at this
  exact this

end Hahn

namespace IterPuiseux

/-- **The valuation ring** of `IterPuiseux n`. -/
noncomputable def integers : (n : ℕ) → Subring (IterPuiseux n)
  | 0 => ⊤
  | n + 1 =>
    { carrier := {f | 0 ≤ (toHahn n f).orderTop ∧ (toHahn n f).coeff 0 ∈ integers n}
      zero_mem' := by simp
      one_mem' := by
        refine ⟨by rw [map_one, orderTop_one], ?_⟩
        rw [map_one, ← single_zero_one, coeff_single_same]
        exact (integers n).one_mem
      add_mem' := fun {f g} hf hg => by
        refine ⟨?_, ?_⟩
        · rw [map_add]; exact (le_min hf.1 hg.1).trans min_orderTop_le_orderTop_add
        · rw [map_add, coeff_add]; exact (integers n).add_mem hf.2 hg.2
      neg_mem' := fun {f} hf => by
        refine ⟨by rw [map_neg, orderTop_neg]; exact hf.1, ?_⟩
        rw [map_neg, coeff_neg]; exact (integers n).neg_mem hf.2
      mul_mem' := fun {f g} hf hg => by
        refine ⟨?_, ?_⟩
        · rw [map_mul]; exact (add_nonneg hf.1 hg.1).trans orderTop_add_le_mul
        · rw [map_mul, coeff_zero_mul_of_nonneg hf.1 hg.1]
          exact (integers n).mul_mem hf.2 hg.2 }

/-- The integral elements: no negative outer exponent, integral constant term. -/
theorem mem_integers_succ (n : ℕ) (f : IterPuiseux (n + 1)) :
    f ∈ integers (n + 1) ↔ 0 ≤ (toHahn n f).orderTop ∧ (toHahn n f).coeff 0 ∈ integers n :=
  Iff.rfl

/-- Reduction at the outer exponent: the coefficient of `s⁰`. -/
noncomputable def reduce (n : ℕ) : integers (n + 1) →+* integers n where
  toFun f := ⟨(toHahn n f).coeff 0, f.2.2⟩
  map_one' := by
    ext; simp only [OneMemClass.coe_one, map_one, ← single_zero_one, coeff_single_same]
  map_mul' f g := by
    ext; simp only [MulMemClass.coe_mul, map_mul, coeff_zero_mul_of_nonneg f.2.1 g.2.1]
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

/-- The reduction at the outer exponent is the coefficient of `s⁰`. -/
theorem coe_reduce (n : ℕ) (f : integers (n + 1)) :
    (reduce n f : IterPuiseux n) = (toHahn n f).coeff 0 := rfl

/-- **The residue map** `𝒪 → ℂ`. -/
noncomputable def residue : (n : ℕ) → integers n →+* ℂ
  | 0 => equivZero.toRingHom.comp (integers 0).subtype
  | n + 1 => (residue n).comp (reduce n)

/-- The residue is the residue of the reduction at the outer exponent. -/
theorem residue_succ (n : ℕ) (f : integers (n + 1)) :
    residue (n + 1) f = residue n (reduce n f) := rfl

/-- The constants `ℂ` are integral. -/
theorem algebraMap_mem_integers : ∀ (n : ℕ) (z : ℂ), algebraMap ℂ (IterPuiseux n) z ∈ integers n
  | 0, _ => Subring.mem_top _
  | n + 1, z => by
    rw [mem_integers_succ, algebraMap_succ, coeff_single_same]
    exact ⟨orderTop_single_le, algebraMap_mem_integers n z⟩

/-- The residue of a constant `z ∈ ℂ` is `z`. -/
theorem residue_algebraMap : ∀ (n : ℕ) (z : ℂ),
    residue n ⟨algebraMap ℂ (IterPuiseux n) z, algebraMap_mem_integers n z⟩ = z
  | 0, _ => rfl
  | n + 1, z => by
    rw [residue_succ]
    have : reduce n ⟨algebraMap ℂ (IterPuiseux (n + 1)) z, algebraMap_mem_integers (n + 1) z⟩ =
        ⟨algebraMap ℂ (IterPuiseux n) z, algebraMap_mem_integers n z⟩ := by
      ext; rw [coe_reduce, algebraMap_succ, coeff_single_same]
    rw [this, residue_algebraMap n]

private theorem zero_eq_toLex_cons (n : ℕ) :
    (0 : Lex (Fin (n + 1) → ℚ)) = toLex (Fin.cons (0 : ℚ) (0 : Fin n → ℚ)) := by
  apply congrArg toLex
  funext i; cases i using Fin.cases <;> rfl

private theorem lex_cons_nonneg_iff {n : ℕ} (o : ℚ) (w : Fin n → ℚ) :
    (0 : Lex (Fin (n + 1) → ℚ)) ≤ toLex (Fin.cons o w) ↔
      0 < o ∨ o = 0 ∧ (0 : Lex (Fin n → ℚ)) ≤ toLex w := by
  rw [zero_eq_toLex_cons]
  refine not_lt.symm.trans ((not_congr (lex_cons_lt_iff o 0 w 0)).trans ?_)
  rcases lt_trichotomy o 0 with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · subst h
    simp only [lt_irrefl, true_and, false_or]
    exact not_lt
  · simp [h, h.ne', not_lt.2 h.le]

private theorem val_nonneg_iff (n : ℕ) {f : IterPuiseux n} (hf : f ≠ 0) :
    0 ≤ val n f ↔ (0 : Lex (Fin n → ℚ)) ≤ toLex (valVec n f) := by
  rw [val_of_ne_zero n hf]
  exact WithTop.coe_le_coe

/-- The valuation ring consists of the elements of nonnegative value. -/
theorem mem_integers_iff : ∀ (n : ℕ) (f : IterPuiseux n), f ∈ integers n ↔ 0 ≤ val n f
  | 0, f => by
    refine ⟨fun _ => ?_, fun _ => Subring.mem_top _⟩
    by_cases hf : f = 0
    · rw [hf, AddValuation.map_zero]; exact le_top
    · rw [val_nonneg_iff 0 hf]; exact le_of_eq (Subsingleton.elim _ _)
  | n + 1, f => by
    by_cases hf : f = 0
    · rw [hf, AddValuation.map_zero]; exact ⟨fun _ => le_top, fun _ => (integers _).zero_mem⟩
    have hx := (toHahn_eq_zero_iff n f).not.2 hf
    rw [val_nonneg_iff _ hf, valVec_succ, lex_cons_nonneg_iff, mem_integers_succ,
      ← order_eq_orderTop_of_ne_zero hx]
    rcases lt_trichotomy (toHahn n f).order 0 with h | h | h
    · simp only [h.not_gt, h.ne, false_or, false_and, iff_false, not_and]
      intro h'; exact absurd (WithTop.coe_le_coe.1 h') (not_le.2 h)
    · have hc : (toHahn n f).coeff 0 = (toHahn n f).leadingCoeff := by rw [leadingCoeff_eq, h]
      have hc0 : (toHahn n f).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hx
      rw [h, hc, mem_integers_iff n, val_nonneg_iff n hc0]
      simp
    · have hc : (toHahn n f).coeff 0 = 0 := coeff_eq_zero_of_lt_order h
      rw [hc]
      simp only [h, true_or, iff_true]
      exact ⟨WithTop.coe_le_coe.2 h.le, (integers n).zero_mem⟩

/-- An integral element with nonzero residue has value `0`. -/
theorem val_eq_zero_of_residue_ne_zero : ∀ (n : ℕ) (f : integers n), residue n f ≠ 0 →
    val n (f : IterPuiseux n) = 0
  | 0, f, h => by
    have hf : (f : IterPuiseux 0) ≠ 0 := fun h0 => h (by
      change equivZero (f : IterPuiseux 0) = 0; rw [h0]; rfl)
    rw [val_of_ne_zero 0 hf]; exact congrArg _ (Subsingleton.elim _ _)
  | n + 1, f, h => by
    rw [residue_succ] at h
    have ih := val_eq_zero_of_residue_ne_zero n _ h
    have hc0 : (toHahn n f).coeff 0 ≠ 0 := fun h0 => h (by
      have : reduce n f = 0 := Subtype.ext h0
      rw [this, map_zero])
    have hx : toHahn n f ≠ 0 := ne_zero_of_coeff_ne_zero hc0
    have hf : (f : IterPuiseux (n + 1)) ≠ 0 := (toHahn_eq_zero_iff n _).not.1 hx
    have ho : (toHahn n f).order = 0 := by
      refine le_antisymm (order_le_of_coeff_ne_zero hc0) ?_
      have := f.2.1
      rw [← order_eq_orderTop_of_ne_zero hx] at this
      exact_mod_cast this
    have hc : (toHahn n f).leadingCoeff = (toHahn n f).coeff 0 := by rw [leadingCoeff_eq, ho]
    have hcv : valVec n (toHahn n f).leadingCoeff = 0 := by
      rw [hc]
      have := ih
      rw [coe_reduce, val_of_ne_zero n hc0] at this
      exact toLex_inj.1 (WithTop.coe_eq_zero.1 this)
    rw [val_of_ne_zero _ hf, valVec_succ, ho, hcv, ← zero_eq_toLex_cons n]
    rfl

/-- An integral element with nonzero residue is a unit of the valuation ring. -/
theorem inv_mem_integers (n : ℕ) (f : integers n) (h : residue n f ≠ 0) :
    (f : IterPuiseux n)⁻¹ ∈ integers n := by
  rw [mem_integers_iff]
  have h0 := val_eq_zero_of_residue_ne_zero n f h
  have hf : (f : IterPuiseux n) ≠ 0 := by
    intro hf; rw [hf, AddValuation.map_zero] at h0; exact WithTop.top_ne_zero h0
  have := (val n).map_mul (f : IterPuiseux n) (f : IterPuiseux n)⁻¹
  rw [mul_inv_cancel₀ hf, AddValuation.map_one, h0, zero_add] at this
  exact this.le

end IterPuiseux

end SeriesFields
