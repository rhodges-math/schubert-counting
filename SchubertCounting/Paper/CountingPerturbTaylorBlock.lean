module

public import SchubertCounting.Paper.CountingPerturbEquivariant
public import SchubertCounting.Paper.CountingPerturbTaylor
public import SchubertCounting.Paper.CountingPerturbTaylorObs

/-! # Observed blocks are Gauss units

A step of the bound on the prefix fractions. Let `M` be an `h × h` relative block over
the field `K(b)` of rational functions in the entries of `b`.

* If the determinant of `M` has Gauss value `0` and `M` is equivariant under simultaneous
  conjugation by `GL_h(ℂ)`, then every entry of `M` is Gauss integral
  (`gaussValFrac_nonneg_of_equivariant`): for equivariant rational matrices,
  `0 = ν det M = h · min ν M_{ij}`.
* If the entries have a common denominator `D` that is integral with constant term `1`, the
  Taylor coefficients of the entries are integral: clearing them
  shows that the entry numerators are integral, so the Taylor coefficients are integral as well.
* The determinant of an observed block is a quotient of two prefix determinants
  (`det_observation_mul`), so it has Gauss value `0` when the two prefix determinants have equal
  finite values.
-/

@[expose] public section

namespace Counting

open MvPowerSeries

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ₀]
  {v : AddValuation K Γ₀}

/-- In a linearly ordered group with top, `n • a = 0` with `n ≠ 0` forces `0 ≤ a`. -/
theorem nonneg_of_nsmul_eq_zero {a : Γ₀} {n : ℕ} (hn : n ≠ 0) (h : n • a = 0) : 0 ≤ a := by
  by_contra hlt
  rw [not_le] at hlt
  have key : ∀ m : ℕ, (m + 1) • a ≤ a := by
    intro m
    induction m with
    | zero => rw [zero_add, one_nsmul]
    | succ m ih =>
      rw [succ_nsmul]
      calc (m + 1) • a + a ≤ a + a := add_le_add_left ih a
        _ ≤ a + 0 := add_le_add_right hlt.le a
        _ = a := add_zero a
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := key m
  rw [h] at this
  exact absurd hlt (not_lt.2 this)

section Equivariant

variable [Algebra ℂ K] {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Entries of an equivariant block with Gauss-unit determinant are Gauss integral** (by the
determinant formula for equivariant rational matrices). -/
theorem gaussValFrac_nonneg_of_equivariant (hv : ComplexResidue v)
    (M : Matrix ι ι (FractionRing (MvPolynomial (J × ι × ι) K)))
    (hG : ∀ u : (Matrix ι ι ℂ)ˣ, IsConjEquivariant (unitMap (algebraMap ℂ K) u) M)
    (hdet : gaussValFrac (J × ι × ι) v M.det = 0) (i l : ι) :
    0 ≤ gaussValFrac (J × ι × ι) v (M i l) := by
  have hM : M ≠ 0 := by
    rintro rfl
    rw [Matrix.det_zero, AddValuation.map_zero] at hdet
    exact LinearOrderedAddCommGroupWithTop.top_ne_zero hdet
  have h := gaussValFrac_det_of_equivariant hv M hM hG
  rw [hdet] at h
  exact (nonneg_of_nsmul_eq_zero Fintype.card_ne_zero h.symm).trans
    (Finset.inf'_le _ (Finset.mem_univ (i, l)))

end Equivariant

end Counting
