module

public import SchubertCounting.SeriesFields.Main
public import Mathlib.Tactic.Linarith

/-!
# Residues in the valuation ring of `𝔽` (proof of Theorem 1.5)

Facts about the valuation ring `integers N` of `𝔽 = IterPuiseux N` and its residue map to `ℂ`
used to reduce the equations of a label at the residue torus:
* an element is a unit of value zero iff it is integral with nonzero residue
  (`ne_zero_valVec_eq_zero_iff`);
* integral elements of positive value have residue zero (`residue_eq_zero_of_pos`);
* the monomials `s^γ` with `γ ≥ 0` are integral, with residue `0` for `γ > 0`
  (`puiseuxMonomial_mem`, `residue_puiseuxMonomial_pos`), and they multiply as exponents add
  (`puiseuxMonomial_sum`, `puiseuxMonomial_nsmul`).
-/

@[expose] public section

namespace Counting

open SeriesFields IterPuiseux

variable {b : ℕ}

/-- The zero of the value group is the value of `0 ∈ ℚ^N`. -/
theorem withTop_zero_eq : (0 : WithTop (Lex (Fin b → ℚ))) = ((toLex 0 : Lex (Fin b → ℚ)) :
    WithTop (Lex (Fin b → ℚ))) := rfl

/-- A lexicographically larger vector has a positive difference. -/
theorem lex_sub_pos {X Y : Fin b → ℚ} (h : toLex Y < toLex X) :
    (0 : Lex (Fin b → ℚ)) < toLex (X - Y) := by
  obtain ⟨i, hi, hlt⟩ := h
  refine ⟨i, fun j hj => ?_, ?_⟩
  · have h' : Y j = X j := hi j hj
    show (0 : ℚ) = X j - Y j
    rw [h', sub_self]
  · have h' : Y i < X i := hlt
    show (0 : ℚ) < X i - Y i
    linarith

/-- A lexicographically larger or equal vector has a nonnegative difference. -/
theorem lex_sub_nonneg {X Y : Fin b → ℚ} (h : toLex Y ≤ toLex X) :
    (0 : Lex (Fin b → ℚ)) ≤ toLex (X - Y) := by
  rcases h.lt_or_eq with h | h
  · exact (lex_sub_pos h).le
  · rw [toLex.injective h, sub_self]; rfl

/-- A nonzero element of nonnegative value is integral. -/
theorem mem_integers_of_valVec {f : IterPuiseux b} (hf : f ≠ 0)
    (h : toLex (0 : Fin b → ℚ) ≤ toLex (valVec b f)) : f ∈ integers b := by
  rw [mem_integers_iff, val_of_ne_zero b hf, withTop_zero_eq]
  exact WithTop.coe_le_coe.2 h

/-- **Integral elements of positive value have residue zero.** -/
theorem residue_eq_zero_of_pos (f : integers b) (h : 0 < val b (f : IterPuiseux b)) :
    residue b f = 0 := by
  by_contra h0
  rw [val_eq_zero_of_residue_ne_zero b f h0] at h
  exact lt_irrefl _ h

/-- **Integral elements of value zero have nonzero residue**: they are units of the valuation
ring. -/
theorem residue_ne_zero_of_val (f : integers b) (h : val b (f : IterPuiseux b) = 0) :
    residue b f ≠ 0 := by
  have hf : (f : IterPuiseux b) ≠ 0 := fun h' => by
    rw [h', AddValuation.map_zero] at h; exact WithTop.top_ne_zero h
  have hv : val b (f : IterPuiseux b)⁻¹ = 0 := by
    have := (val b).map_mul (f : IterPuiseux b) (f : IterPuiseux b)⁻¹
    rwa [mul_inv_cancel₀ hf, AddValuation.map_one, h, zero_add, eq_comm] at this
  have hinv : (f : IterPuiseux b)⁻¹ ∈ integers b := by rw [mem_integers_iff, hv]
  have h1 : residue b f * residue b ⟨_, hinv⟩ = 1 := by
    rw [← map_mul, ← map_one (residue b)]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ hf)
  exact left_ne_zero_of_mul_eq_one h1

/-- **Units of value zero**: `f ≠ 0` with `ν f = 0` iff `f` is integral with nonzero residue. -/
theorem ne_zero_valVec_eq_zero_iff {f : IterPuiseux b} :
    (f ≠ 0 ∧ valVec b f = 0) ↔ ∃ h : f ∈ integers b, residue b ⟨f, h⟩ ≠ 0 := by
  constructor
  · rintro ⟨hf, hv⟩
    have hval : val b f = 0 := by rw [val_of_ne_zero b hf, hv]; rfl
    have hm : f ∈ integers b := by rw [mem_integers_iff, hval]
    exact ⟨hm, residue_ne_zero_of_val ⟨f, hm⟩ hval⟩
  · rintro ⟨hm, hr⟩
    have hval := val_eq_zero_of_residue_ne_zero b ⟨f, hm⟩ hr
    have hf : f ≠ 0 := fun h' => by
      simp only [h', AddValuation.map_zero] at hval; exact WithTop.top_ne_zero hval
    refine ⟨hf, ?_⟩
    rw [val_of_ne_zero b hf, withTop_zero_eq, WithTop.coe_inj] at hval
    exact toLex.injective hval

/-- The monomial `s^γ` with `γ ≥ 0` is integral. -/
theorem puiseuxMonomial_mem {γ : Fin b → ℚ} (h : toLex (0 : Fin b → ℚ) ≤ toLex γ) :
    IterPuiseux.monomial b γ ∈ integers b :=
  mem_integers_of_valVec (monomial_ne_zero b γ) (by rwa [valVec_monomial])

/-- The monomial `s^γ` with `γ > 0` has residue zero. -/
theorem residue_puiseuxMonomial_pos {γ : Fin b → ℚ} (h : toLex (0 : Fin b → ℚ) < toLex γ) :
    residue b ⟨IterPuiseux.monomial b γ, puiseuxMonomial_mem h.le⟩ = 0 :=
  residue_eq_zero_of_pos _ (by
    rw [val_of_ne_zero b (monomial_ne_zero b γ), valVec_monomial, withTop_zero_eq]
    exact WithTop.coe_lt_coe.2 h)

/-- `s^{∑ γ_i} = ∏ s^{γ_i}`. -/
theorem puiseuxMonomial_sum {ι : Type*} (s : Finset ι) (γ : ι → Fin b → ℚ) :
    IterPuiseux.monomial b (∑ i ∈ s, γ i) = ∏ i ∈ s, IterPuiseux.monomial b (γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, monomial_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, monomial_add, ih]

/-- `s^{k γ} = (s^γ)^k`. -/
theorem puiseuxMonomial_nsmul (γ : Fin b → ℚ) (k : ℕ) :
    IterPuiseux.monomial b (k • γ) = IterPuiseux.monomial b γ ^ k := by
  induction k with
  | zero => rw [zero_smul, monomial_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, monomial_add, ih, pow_succ]

end Counting
