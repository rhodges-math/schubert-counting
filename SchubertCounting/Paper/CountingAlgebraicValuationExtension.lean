import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Algebraic.Defs

/-! # Extending valuations and comparing value groups along algebraic extensions -/

namespace Counting

variable {F L Γ : Type*} [Field F] [Field L] [Algebra F L] [LinearOrderedCommGroupWithZero Γ]

/-- A valuation extends to the overfield, with its restriction equivalent to
the original valuation on its value group. -/
theorem valuation_has_extension (v : Valuation F Γ) :
    ∃ W : ValuationSubring L, v.IsEquiv (W.valuation.comap (algebraMap F L)) := by
  let V := v.valuationSubring
  let _ : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)
  let f := (algebraMap F L).comp V.toSubring.subtype
  obtain ⟨W, hin, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨W, Valuation.isEquiv_of_val_le_one ?_⟩
  intro x
  change v x ≤ 1 ↔ W.valuation (algebraMap F L x) ≤ 1
  rw [W.valuation_le_one_iff]
  constructor
  · intro hx
    exact hin (⟨x, hx⟩ : V)
  · intro hx
    by_contra! hv
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [Valuation.map_zero] at hv
      exact (not_lt_of_ge zero_le_one) hv
    have hvInv : v x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hv
    let z : V := ⟨x⁻¹, hvInv.le⟩
    let b : W := ⟨algebraMap F L x, hx⟩
    let φ := f.codRestrict W.toSubring hin
    have hMul : φ z * b = 1 := by
      apply Subtype.ext
      change algebraMap F L (x⁻¹) * algebraMap F L x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    let _ : IsLocalHom φ := hlocal
    have hz : IsUnit z := IsUnit.of_map φ z (IsUnit.of_mul_eq_one b hMul)
    have hOne := (V.valuation_eq_one_iff z).mp hz
    have hvOne := (Valuation.isEquiv_valuation_valuationSubring v).eq_one_iff_eq_one.2 hOne
    exact hvInv.ne hvOne

private theorem power_eq_valuation_of_term_tie (v : Valuation L Γ) (x : L)
    (hx : x ≠ 0) (a b : F) (hb : b ≠ 0) (i j : ℕ) (hij : i < j)
    (htie : v (algebraMap F L a * x ^ i) = v (algebraMap F L b * x ^ j)) :
    v x ^ (j - i) = v (algebraMap F L (a / b)) := by
  have hB : v (algebraMap F L b) ≠ 0 :=
    (map_ne_zero v).mpr ((map_ne_zero (algebraMap F L)).mpr hb)
  have hP : v x ^ i ≠ 0 := pow_ne_zero _ ((map_ne_zero v).mpr hx)
  simp only [map_div₀]
  apply (eq_div_iff hB).2
  apply mul_left_cancel₀ hP
  rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow,
    show v x ^ j = v x ^ i * v x ^ (j - i) by
      rw [← pow_add, Nat.add_sub_of_le hij.le]] at htie
  calc
    _ = v (algebraMap F L b) * (v x ^ i * v x ^ (j - i)) := by ac_rfl
    _ = v (algebraMap F L a) * v x ^ i := htie.symm
    _ = _ := mul_comm _ _

/-- Every nonzero value of an algebraic element has a positive power in the
value group of the base. A zero polynomial evaluation forces two terms with
the same maximal value. -/
theorem valuation_algebraic_power_in_range (v : Valuation L Γ) (x : L)
    (hx : x ≠ 0) (ha : IsAlgebraic F x) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : F, a ≠ 0 ∧ v x ^ m = v (algebraMap F L a) := by
  classical
  obtain ⟨p, hp, hroot⟩ := ha
  let term (i : ℕ) := algebraMap F L (p.coeff i) * x ^ i
  have hs : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  have hz : ∑ i ∈ p.support, term i = 0 := by
    simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, term] using hroot
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support (fun i => v (term i)) hs
  obtain ⟨i, hi, hij, htie⟩ : ∃ i ∈ p.support, i ≠ j ∧ v (term i) = v (term j) := by
    by_contra! he
    have hstrict (i : ℕ) (hi : i ∈ p.support \ {j}) : v (term i) < v (term j) :=
      lt_of_le_of_ne (hmax i (Finset.mem_sdiff.mp hi).1)
        (he i (Finset.mem_sdiff.mp hi).1 (by simpa using (Finset.mem_sdiff.mp hi).2))
    have hb := v.map_sum_eq_of_lt hj hstrict
    have hj0 : term j ≠ 0 :=
      mul_ne_zero ((map_ne_zero (algebraMap F L)).mpr (Polynomial.mem_support_iff.mp hj))
        (pow_ne_zero _ hx)
    rw [hz, v.map_zero] at hb
    have hVj : v (term j) ≠ 0 := (map_ne_zero v).mpr hj0
    exact hVj hb.symm
  have hi0 := Polynomial.mem_support_iff.mp hi
  have hj0 := Polynomial.mem_support_iff.mp hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact ⟨j - i, Nat.sub_pos_of_lt hij, _, div_ne_zero hi0 hj0,
      power_eq_valuation_of_term_tie v x hx _ _ hj0 i j hij htie⟩
  · exact ⟨i - j, Nat.sub_pos_of_lt hji, _, div_ne_zero hj0 hi0,
      power_eq_valuation_of_term_tie v x hx _ _ hi0 j i hji htie.symm⟩

end Counting
