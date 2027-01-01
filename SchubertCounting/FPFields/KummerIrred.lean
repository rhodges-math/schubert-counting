module

public import SchubertCounting.FPFields.KummerMath

/-!
# The Frobenius orbit of a Kummer root

When the field contains a primitive `l`-th root of unity, Frobenius over the field multiplies
a root of `X^l - c` by an `l`-th root of unity. If the root lies outside the field, its degree
is `l`, proving irreducibility when there is no root in the field.
-/

@[expose] public section

namespace FPFields

open Polynomial

/-- The binomial of prime degree without a root is irreducible in the presence of the roots
of unity, by the Frobenius orbit of a root of an irreducible factor. -/
theorem irreducible_binom_of_frobenius {K : Type*} [Field K] [Fintype K]
    {l : ℕ} (hl : l.Prime) {ζ c : K} (hζ : IsPrimitiveRoot ζ l) (hno : ∀ a : K, a ^ l ≠ c) :
    Irreducible (X ^ l - C c) := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have hc : c ≠ 0 := by simpa only [zero_pow hl.ne_zero, ne_comm] using hno 0
  set f := X ^ l - C c
  have hfm : f.Monic := monic_X_pow_sub_C c hl.ne_zero
  have hfd : f.natDegree = l := natDegree_X_pow_sub_C _
  have hnu : ¬ IsUnit f := fun h => hl.ne_zero (hfd ▸ natDegree_eq_zero_of_isUnit h)
  obtain ⟨g, hgi, hgd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hfm.ne_zero
  have : Fact (Irreducible g) := ⟨hgi⟩
  let q := Fintype.card K
  let α := AdjoinRoot.root g
  let e := algebraMap K (AdjoinRoot g)
  have hα : α ^ l = e c := by
    have h0 : aeval α f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hgd
    simpa only [f, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using h0
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, zero_pow hl.ne_zero] at hα
    exact hc (e.injective (hα.symm.trans (map_zero e).symm))
  let w := α ^ q / α
  have hw : w ^ l = 1 := by
    rw [div_pow, ← pow_mul, mul_comm q l, pow_mul, hα, ← map_pow, FiniteField.pow_card,
      div_self ((_root_.map_ne_zero e).2 hc)]
  have hζ' : IsPrimitiveRoot (e ζ) l := hζ.map_of_injective e.injective
  obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hw
  have hwi : e (ζ ^ i) = w := by rw [map_pow, hi]
  have hwq : w ^ q = w := by rw [← hwi, ← map_pow, FiniteField.pow_card]
  have hstep : ∀ k : ℕ, α ^ q ^ k = w ^ k * α := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_one, pow_zero, one_mul]
    | succ k ih =>
      have hm := div_mul_cancel₀ (α ^ q) hα0
      change w * α = α ^ q at hm
      rw [pow_succ q, pow_mul, ih, mul_pow, ← pow_mul, mul_comm k q, pow_mul, hwq, ← hm,
        ← mul_assoc, ← pow_succ]
  have ha : α ^ q ^ l = α := by rw [hstep, hw, one_mul]
  have hn : α ∉ e.range := by
    rintro ⟨x, hx⟩
    exact hno x (e.injective (by rw [map_pow, hx, hα]))
  have hgd' := natDegree_minpoly_of_fix (L := AdjoinRoot g) hl
    (AdjoinRoot.isIntegral_root hgi.ne_zero) ha hn
  rw [AdjoinRoot.minpoly_root hgi.ne_zero,
    natDegree_mul hgi.ne_zero (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hgi.ne_zero))),
    natDegree_C, add_zero] at hgd'
  exact (associated_of_dvd_of_natDegree_le hgd hfm.ne_zero (hfd.trans hgd'.symm).le).irreducible hgi

end FPFields
