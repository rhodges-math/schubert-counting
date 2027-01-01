module

public import SchubertCounting.SeriesFields.Tower
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.Algebra.Group.Fin.Tuple

/-!
# The valuation of `𝔽`

The value of a nonzero element of `IterPuiseux (n + 1)` records its lowest outer exponent,
followed recursively by the value of its lowest coefficient. Values lie in `ℚ^n` with
the lexicographic order. We also record the lowest coefficient in `ℂ`, so that the lowest term of
`f` is `lowest f • s ^ (valVec f)`, and show that lowest coefficients and values are multiplicative.
-/

@[expose] public section

namespace SeriesFields

open HahnSeries

section Lex

variable {n : ℕ}

/-- The lexicographic order on `ℚ^{n+1}`: first coordinate, then the rest. -/
theorem lex_cons_lt_iff (a b : ℚ) (v w : Fin n → ℚ) :
    toLex (Fin.cons a v : Fin (n + 1) → ℚ) < toLex (Fin.cons b w) ↔
      a < b ∨ a = b ∧ toLex v < toLex w := by
  change Pi.Lex (· < ·) (· < ·) _ _ ↔ _ ∨ _ ∧ Pi.Lex (· < ·) (· < ·) _ _
  constructor
  · rintro ⟨i, hi, hlt⟩
    cases i using Fin.cases with
    | zero => left; simpa using hlt
    | succ i =>
      right
      refine ⟨by simpa using hi 0 (Fin.succ_pos i), i, fun j hj => ?_, by simpa using hlt⟩
      simpa using hi j.succ (Fin.succ_lt_succ_iff.2 hj)
  · rintro (h | ⟨rfl, i, hi, hlt⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa using h⟩
    · refine ⟨i.succ, fun j hj => ?_, by simpa using hlt⟩
      cases j using Fin.cases with
      | zero => rfl
      | succ j => simpa using hi j (Fin.succ_lt_succ_iff.1 hj)

/-- With equal first coordinates, the lexicographic order compares the rest. -/
theorem lex_cons_le_cons_iff (a : ℚ) (v w : Fin n → ℚ) :
    toLex (Fin.cons a v : Fin (n + 1) → ℚ) ≤ toLex (Fin.cons a w) ↔ toLex v ≤ toLex w := by
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · rcases (lex_cons_lt_iff a a v w).1 h with h' | ⟨-, h'⟩
      · exact absurd h' (lt_irrefl a)
      · exact h'.le
    · have := congrArg (fun x => Fin.tail (ofLex x)) h
      simp only [ofLex_toLex, Fin.tail_cons] at this
      rw [this]
  · intro h
    rcases h.lt_or_eq with h | h
    · exact ((lex_cons_lt_iff a a v w).2 (Or.inr ⟨rfl, h⟩)).le
    · rw [toLex_inj.1 h]

/-- Addition of vectors `(a, v)` and `(b, w)` is coordinatewise. -/
theorem cons_add_cons' (a b : ℚ) (v w : Fin n → ℚ) :
    (Fin.cons a v : Fin (n + 1) → ℚ) + Fin.cons b w = Fin.cons (a + b) (v + w) := by
  funext i; cases i using Fin.cases <;> rfl

end Lex

section Hahn

variable {R : Type*} [Field R]

private theorem hahn_add_of_order_lt {x y : HahnSeries ℚ R} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.order < y.order) :
    x + y ≠ 0 ∧ (x + y).order = x.order ∧ (x + y).leadingCoeff = x.leadingCoeff := by
  have ht : x.orderTop < y.orderTop := by
    rw [← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hy]
    exact WithTop.coe_lt_coe.2 h
  have h1 := orderTop_add_eq_left ht
  have hxy : x + y ≠ 0 := fun h0 => by
    rw [h0, orderTop_zero] at h1; exact (orderTop_ne_top.2 hx) h1.symm
  refine ⟨hxy, ?_, leadingCoeff_add_eq_left ht⟩
  rw [← order_eq_orderTop_of_ne_zero hxy, ← order_eq_orderTop_of_ne_zero hx] at h1
  exact WithTop.coe_injective h1

private theorem hahn_add_of_order_eq {x y : HahnSeries ℚ R} (hxy : x + y ≠ 0)
    (h : x.order = y.order) :
    (x.leadingCoeff + y.leadingCoeff ≠ 0 → (x + y).order = x.order ∧
        (x + y).leadingCoeff = x.leadingCoeff + y.leadingCoeff) ∧
      (x.leadingCoeff + y.leadingCoeff = 0 → x.order < (x + y).order) := by
  have hc : (x + y).coeff x.order = x.leadingCoeff + y.leadingCoeff := by
    rw [coeff_add, leadingCoeff_eq, leadingCoeff_eq, h]
  have hle : x.order ≤ (x + y).order := by
    have := min_order_le_order_add hxy
    rwa [h, min_self, ← h] at this
  refine ⟨fun hne => ?_, fun h0 => ?_⟩
  · have heq : (x + y).order = x.order :=
      le_antisymm (order_le_of_coeff_ne_zero (hc ▸ hne)) hle
    exact ⟨heq, by rw [leadingCoeff_eq, heq, hc]⟩
  · refine lt_of_le_of_ne hle fun heq => ?_
    have := leadingCoeff_ne_zero.2 hxy
    rw [leadingCoeff_eq, ← heq, hc] at this
    exact this h0

end Hahn

namespace IterPuiseux

/-- The value of a nonzero element, as a plain vector in `ℚ^n` (`0` at `0`). -/
noncomputable def valVec : (n : ℕ) → IterPuiseux n → (Fin n → ℚ)
  | 0, _ => 0
  | n + 1, f => Fin.cons (toHahn n f).order (valVec n (toHahn n f).leadingCoeff)

/-- The lowest coefficient in `ℂ`: the lowest term of `f` is `lowest f • s ^ valVec f`. -/
noncomputable def lowest : (n : ℕ) → IterPuiseux n → ℂ
  | 0, f => equivZero f
  | n + 1, f => lowest n (toHahn n f).leadingCoeff

/-- The value: the lowest outer exponent, then the value of its coefficient. -/
theorem valVec_succ (n : ℕ) (f : IterPuiseux (n + 1)) :
    valVec (n + 1) f = Fin.cons (toHahn n f).order (valVec n (toHahn n f).leadingCoeff) := rfl

/-- The lowest coefficient is that of the lowest outer coefficient. -/
theorem lowest_succ (n : ℕ) (f : IterPuiseux (n + 1)) :
    lowest (n + 1) f = lowest n (toHahn n f).leadingCoeff := rfl

/-- An element is zero iff its Hahn series is zero. -/
theorem toHahn_eq_zero_iff (n : ℕ) (f : IterPuiseux (n + 1)) : toHahn n f = 0 ↔ f = 0 :=
  ⟨fun h => toHahn_injective n (h.trans (map_zero _).symm), fun h => h ▸ map_zero _⟩

/-- The lowest coefficient vanishes only at `0`. -/
theorem lowest_eq_zero_iff : ∀ (n : ℕ) (f : IterPuiseux n), lowest n f = 0 ↔ f = 0
  | 0, f => Iff.rfl
  | n + 1, f => by
    rw [lowest_succ, lowest_eq_zero_iff n, leadingCoeff_eq_zero, toHahn_eq_zero_iff]

/-- The lowest coefficient is multiplicative. -/
theorem lowest_mul : ∀ (n : ℕ) (f g : IterPuiseux n), lowest n (f * g) = lowest n f * lowest n g
  | 0, f, g => rfl
  | n + 1, f, g => by
    rw [lowest_succ, map_mul, leadingCoeff_mul, lowest_mul n]; rfl

/-- The lowest coefficient of `1` is `1`. -/
theorem lowest_one : ∀ n : ℕ, lowest n 1 = 1
  | 0 => rfl
  | n + 1 => by rw [lowest_succ, map_one, leadingCoeff_one, lowest_one n]

/-- The value of `1` is `0`. -/
theorem valVec_one : ∀ n : ℕ, valVec n 1 = 0
  | 0 => rfl
  | n + 1 => by
    rw [valVec_succ, map_one, leadingCoeff_one, valVec_one n, order_one]
    funext i; cases i using Fin.cases <;> rfl

/-- The value of a product of nonzero elements is the sum of the values. -/
theorem valVec_mul : ∀ (n : ℕ) {f g : IterPuiseux n}, f ≠ 0 → g ≠ 0 →
    valVec n (f * g) = valVec n f + valVec n g
  | 0, _, _, _, _ => Subsingleton.elim _ _
  | n + 1, f, g, hf, hg => by
    have hf' := (toHahn_eq_zero_iff n f).not.2 hf
    have hg' := (toHahn_eq_zero_iff n g).not.2 hg
    rw [valVec_succ, valVec_succ, valVec_succ, map_mul, order_mul hf' hg', leadingCoeff_mul,
      valVec_mul n (leadingCoeff_ne_zero.2 hf') (leadingCoeff_ne_zero.2 hg'), cons_add_cons']

/-- The ultrametric inequality for the values of nonzero elements. -/
theorem min_valVec_le : ∀ (n : ℕ) {f g : IterPuiseux n}, f ≠ 0 → g ≠ 0 → f + g ≠ 0 →
    min (toLex (valVec n f)) (toLex (valVec n g)) ≤ toLex (valVec n (f + g))
  | 0, _, _, _, _, _ => le_of_eq (Subsingleton.elim _ _)
  | n + 1, f, g, hf, hg, hfg => by
    have hf' := (toHahn_eq_zero_iff n f).not.2 hf
    have hg' := (toHahn_eq_zero_iff n g).not.2 hg
    have hfg' := (toHahn_eq_zero_iff n (f + g)).not.2 hfg
    rw [map_add] at hfg'
    simp only [valVec_succ, map_add]
    rcases lt_trichotomy (toHahn n f).order (toHahn n g).order with h | h | h
    · obtain ⟨-, ho, hl⟩ := hahn_add_of_order_lt hf' hg' h
      rw [ho, hl]; exact min_le_left _ _
    · by_cases hs : (toHahn n f).leadingCoeff + (toHahn n g).leadingCoeff = 0
      · exact (min_le_left _ _).trans (le_of_lt ((lex_cons_lt_iff _ _ _ _).2
          (Or.inl ((hahn_add_of_order_eq hfg' h).2 hs))))
      · obtain ⟨ho, hl⟩ := (hahn_add_of_order_eq hfg' h).1 hs
        rw [ho, hl, h]
        have ih := min_valVec_le n (leadingCoeff_ne_zero.2 hf') (leadingCoeff_ne_zero.2 hg') hs
        rcases min_le_iff.1 ih with h1 | h1
        · rw [← h]
          exact (min_le_left _ _).trans ((lex_cons_le_cons_iff _ _ _).2 h1)
        · exact (min_le_right _ _).trans ((lex_cons_le_cons_iff _ _ _).2 h1)
    · obtain ⟨-, ho, hl⟩ := hahn_add_of_order_lt hg' hf' h
      rw [add_comm (toHahn n f), ho, hl]; exact min_le_right _ _

open Classical in
/-- The value as an element of `WithTop (Lex (ℚ^n))`, with `⊤` at `0`. -/
noncomputable def valFun (n : ℕ) (f : IterPuiseux n) : WithTop (Lex (Fin n → ℚ)) :=
  if f = 0 then ⊤ else ((toLex (valVec n f) : Lex (Fin n → ℚ)) : WithTop (Lex (Fin n → ℚ)))

/-- **The valuation** `ν` of `𝔽`, with values in `ℚ^n` ordered lexicographically. -/
noncomputable def val (n : ℕ) : AddValuation (IterPuiseux n) (WithTop (Lex (Fin n → ℚ))) :=
  AddValuation.of (valFun n) (by simp [valFun]) (by simp [valFun, valVec_one])
    (fun f g => by
      by_cases hf : f = 0
      · rw [hf, zero_add]; exact min_le_right _ _
      by_cases hg : g = 0
      · rw [hg, add_zero]; exact min_le_left _ _
      unfold valFun
      by_cases hfg : f + g = 0
      · simp [hfg]
      simp only [hf, hg, hfg, ↓reduceIte]
      rw [← WithTop.coe_min, WithTop.coe_le_coe]
      exact min_valVec_le n hf hg hfg)
    (fun f g => by
      unfold valFun
      by_cases hf : f = 0
      · simp [hf]
      by_cases hg : g = 0
      · simp [hg]
      simp only [hf, hg, mul_eq_zero, or_self, ↓reduceIte, valVec_mul n hf hg]
      rfl)

/-- The valuation of a nonzero element is its value vector in `ℚ^n` lex. -/
theorem val_of_ne_zero (n : ℕ) {f : IterPuiseux n} (hf : f ≠ 0) :
    val n f = ((toLex (valVec n f) : Lex (Fin n → ℚ)) : WithTop (Lex (Fin n → ℚ))) := by
  simp [val, valFun, hf]

/-- The lowest coefficient of an inverse is the inverse. -/
theorem lowest_inv (n : ℕ) (f : IterPuiseux n) : lowest n f⁻¹ = (lowest n f)⁻¹ := by
  by_cases hf : f = 0
  · simp [hf, (lowest_eq_zero_iff n 0).2 rfl]
  have h := lowest_mul n f f⁻¹
  rw [mul_inv_cancel₀ hf, lowest_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The value of an inverse is the negative of the value. -/
theorem valVec_inv (n : ℕ) {f : IterPuiseux n} (hf : f ≠ 0) : valVec n f⁻¹ = -valVec n f := by
  have h := valVec_mul n hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, valVec_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The monomial `s ^ γ` of `IterPuiseux n`. -/
noncomputable def monomial : (n : ℕ) → (Fin n → ℚ) → IterPuiseux n
  | 0, _ => 1
  | n + 1, γ => ofHahn n (single (γ 0) (monomial n (Fin.tail γ))) (single_mem_puiseux _ _ _)

/-- The monomial `s^γ` is `s₁^{γ₀}` times the monomial in the inner variables. -/
theorem toHahn_monomial (n : ℕ) (γ : Fin (n + 1) → ℚ) :
    toHahn n (monomial (n + 1) γ) = single (γ 0) (monomial n (Fin.tail γ)) := rfl

/-- Monomials are nonzero. -/
theorem monomial_ne_zero : ∀ (n : ℕ) (γ : Fin n → ℚ), monomial n γ ≠ 0
  | 0, _ => one_ne_zero
  | n + 1, γ => fun h => by
    have := congrArg (toHahn n) h
    rw [toHahn_monomial, map_zero, single_eq_zero_iff] at this
    exact monomial_ne_zero n _ this

/-- The value of `s^γ` is `γ`. -/
theorem valVec_monomial : ∀ (n : ℕ) (γ : Fin n → ℚ), valVec n (monomial n γ) = γ
  | 0, γ => Subsingleton.elim _ _
  | n + 1, γ => by
    rw [valVec_succ, toHahn_monomial, order_single (monomial_ne_zero n _), leadingCoeff_of_single,
      valVec_monomial n, Fin.cons_self_tail]

/-- The valuation of `s^γ` is `γ`. -/
theorem val_monomial (n : ℕ) (γ : Fin n → ℚ) :
    val n (monomial n γ) = ((toLex γ : Lex (Fin n → ℚ)) : WithTop (Lex (Fin n → ℚ))) := by
  rw [val_of_ne_zero n (monomial_ne_zero n γ), valVec_monomial]

/-- `s^{γ+δ} = s^γ s^δ`. -/
theorem monomial_add : ∀ (n : ℕ) (γ δ : Fin n → ℚ),
    monomial n (γ + δ) = monomial n γ * monomial n δ
  | 0, _, _ => (mul_one 1).symm
  | n + 1, γ, δ => toHahn_injective n (by
    rw [map_mul, toHahn_monomial, toHahn_monomial, toHahn_monomial, single_mul_single,
      Pi.add_apply]
    congr 1
    exact monomial_add n _ _)

/-- `s^0 = 1`. -/
theorem monomial_zero (n : ℕ) : monomial n 0 = 1 := by
  have h := monomial_add n 0 0
  rw [add_zero] at h
  exact (mul_eq_left₀ (monomial_ne_zero n 0)).1 h.symm

/-- The lowest term `lowest f • s ^ ν f` of an element. -/
noncomputable def lowestTerm (n : ℕ) (f : IterPuiseux n) : IterPuiseux n :=
  algebraMap ℂ (IterPuiseux n) (lowest n f) * monomial n (valVec n f)

/-- The lowest term of a product is the product of the lowest terms. -/
theorem lowestTerm_mul (n : ℕ) (f g : IterPuiseux n) :
    lowestTerm n (f * g) = lowestTerm n f * lowestTerm n g := by
  by_cases hf : f = 0
  · simp [lowestTerm, hf, (lowest_eq_zero_iff n 0).2 rfl]
  by_cases hg : g = 0
  · simp [lowestTerm, hg, (lowest_eq_zero_iff n 0).2 rfl]
  rw [lowestTerm, lowestTerm, lowestTerm, lowest_mul, valVec_mul n hf hg, monomial_add, map_mul]
  ring

end IterPuiseux

end SeriesFields
