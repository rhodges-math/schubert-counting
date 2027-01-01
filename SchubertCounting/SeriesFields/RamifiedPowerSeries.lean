module

public import SchubertCounting.SeriesFields.Puiseux

/-!
# Ramified power series inside the Puiseux field

For `a ≥ 1` the map `k⟦t⟧ → k((t^{1/a}))`, `t ↦ t^{1/a}`, is an injective ring homomorphism into
the Puiseux field. Its image consists of the series with exponents in `(1/a) ℕ`. Finitely many
Puiseux series without negative exponents lie in one such image. This is the step "clear a common
denominator of the outer exponents" in the lifting of solutions over Puiseux fields.
-/

@[expose] public section

namespace SeriesFields

open HahnSeries

variable (k : Type*) [Field k]

/-- The exponent map `n ↦ n / a` on natural numbers. -/
def ramExpNat (a : ℕ+) : ℕ →+ ℚ :=
  (AddMonoidHom.mulLeft ((a : ℚ)⁻¹)).comp (Nat.castAddMonoidHom ℚ)

/-- The ramification of natural exponents sends `n` to `n / a`. -/
theorem ramExpNat_apply (a : ℕ+) (n : ℕ) : ramExpNat a n = (n : ℚ) / a := by
  simp [ramExpNat, div_eq_inv_mul]

/-- The ramification of natural exponents preserves the order. -/
theorem ramExpNat_le_iff (a : ℕ+) (m n : ℕ) : ramExpNat a m ≤ ramExpNat a n ↔ m ≤ n := by
  rw [ramExpNat_apply, ramExpNat_apply, div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

/-- The ramification of natural exponents is injective. -/
theorem ramExpNat_injective (a : ℕ+) : Function.Injective (ramExpNat a) := fun m n h =>
  le_antisymm ((ramExpNat_le_iff a m n).1 h.le) ((ramExpNat_le_iff a n m).1 h.ge)

/-- The ramified power series map `k⟦t⟧ → k((t^{1/a}))`, `t ↦ t^{1/a}`. -/
noncomputable def ramPS (a : ℕ+) : PowerSeries k →+* HahnSeries ℚ k :=
  (embDomainRingHom (ramExpNat a) (ramExpNat_injective a) (ramExpNat_le_iff a)).comp
    (toPowerSeries (R := k)).symm.toRingHom

private theorem ramPS_apply (a : ℕ+) (y : PowerSeries k) :
    ramPS k a y = embDomain ⟨⟨ramExpNat a, ramExpNat_injective a⟩, ramExpNat_le_iff a _ _⟩
      ((toPowerSeries (R := k)).symm y) := rfl

/-- The coefficient of `t^{n/a}` of the ramified series is the `n`-th coefficient. -/
theorem coeff_ramPS (a : ℕ+) (y : PowerSeries k) (n : ℕ) :
    (ramPS k a y).coeff ((n : ℚ) / a) = PowerSeries.coeff n y := by
  rw [← ramExpNat_apply, ramPS_apply]
  exact (embDomain_mk_coeff (ramExpNat_injective a) (ramExpNat_le_iff a)).trans
    coeff_toPowerSeries_symm

/-- Ramification preserves the constant coefficient. -/
theorem coeff_ramPS_zero (a : ℕ+) (y : PowerSeries k) :
    (ramPS k a y).coeff 0 = PowerSeries.constantCoeff y := by
  have := coeff_ramPS k a y 0
  rwa [Nat.cast_zero, zero_div, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this

/-- The image of `k⟦t^{1/a}⟧`: exponents in `(1/a)ℕ`. -/
theorem mem_range_ramPS_iff (a : ℕ+) (x : HahnSeries ℚ k) :
    x ∈ (ramPS k a).range ↔ ∀ q ∈ x.support, ∃ n : ℕ, q = n / a := by
  have e := mem_range_embDomain_iff (R := k)
    ⟨⟨ramExpNat a, ramExpNat_injective a⟩, ramExpNat_le_iff a _ _⟩ x
  rw [RingHom.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ q hq
    obtain ⟨n, hn⟩ := e.1 ⟨_, (ramPS_apply k a y).symm⟩ hq
    exact ⟨n, by rw [← hn]; exact ramExpNat_apply a n⟩
  · intro h
    obtain ⟨z, hz⟩ := e.2 fun q hq => by
      obtain ⟨n, hn⟩ := h q hq
      exact ⟨n, by rw [hn]; exact ramExpNat_apply a n⟩
    exact ⟨toPowerSeries z, by rw [ramPS_apply, RingEquiv.symm_apply_apply]; exact hz⟩

/-- A ramified power series has no negative exponents. -/
theorem coeff_ramPS_of_neg (a : ℕ+) (y : PowerSeries k) {q : ℚ} (hq : q < 0) :
    (ramPS k a y).coeff q = 0 := by
  by_contra h
  obtain ⟨n, rfl⟩ := (mem_range_ramPS_iff k a _).1 ⟨y, rfl⟩ q ((mem_support _ _).2 h)
  exact absurd hq (not_lt.2 (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _)))

/-- Ramification of power series is injective. -/
theorem ramPS_injective (a : ℕ+) : Function.Injective (ramPS k a) := by
  intro y z h
  ext n
  rw [← coeff_ramPS k a y n, ← coeff_ramPS k a z n, h]

/-- Ramified power series are Puiseux series. -/
theorem ramPS_mem_puiseux (a : ℕ+) (y : PowerSeries k) : ramPS k a y ∈ puiseux k := by
  rw [mem_puiseux_iff]
  refine ⟨a, fun q hq => ?_⟩
  obtain ⟨n, rfl⟩ := (mem_range_ramPS_iff k a _).1 ⟨y, rfl⟩ q hq
  exact ⟨n, by push_cast; rfl⟩

/-- `k⟦t^{1/a}⟧ ⊆ k⟦t^{1/b}⟧` when `a` divides `b`. -/
theorem mem_range_ramPS_of_dvd {a b : ℕ+} (hab : a ∣ b) {x : HahnSeries ℚ k}
    (hx : x ∈ (ramPS k a).range) : x ∈ (ramPS k b).range := by
  obtain ⟨c, rfl⟩ := hab
  rw [mem_range_ramPS_iff] at hx ⊢
  intro q hq
  obtain ⟨n, rfl⟩ := hx q hq
  refine ⟨n * c, ?_⟩
  push_cast
  rw [mul_div_mul_right _ _ (by positivity)]

/-- A Puiseux series without negative exponents is a ramified power series. -/
theorem exists_mem_range_ramPS {x : HahnSeries ℚ k} (hx : x ∈ puiseux k)
    (hneg : ∀ q < 0, x.coeff q = 0) : ∃ a : ℕ+, x ∈ (ramPS k a).range := by
  obtain ⟨a, ha⟩ := (mem_puiseux_iff k x).1 hx
  refine ⟨a, (mem_range_ramPS_iff k a x).2 fun q hq => ?_⟩
  obtain ⟨n, rfl⟩ := ha q hq
  have hpos : (0 : ℚ) < ((a : ℕ) : ℚ) := by exact_mod_cast a.pos
  have hn : 0 ≤ n := by
    by_contra h
    refine (mem_support _ _).1 hq (hneg _ ?_)
    rw [div_lt_iff₀ hpos, zero_mul]
    exact_mod_cast not_le.1 h
  refine ⟨n.toNat, ?_⟩
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hn).symm

/-- **Common denominators.** Finitely many Puiseux series without negative exponents are
ramified power series for one common ramification. -/
theorem exists_forall_mem_range_ramPS {ι : Type*} [Finite ι] (x : ι → HahnSeries ℚ k)
    (hx : ∀ i, x i ∈ puiseux k) (hneg : ∀ i, ∀ q < 0, (x i).coeff q = 0) :
    ∃ a : ℕ+, ∀ i, x i ∈ (ramPS k a).range := by
  have := Fintype.ofFinite ι
  choose a ha using fun i => exists_mem_range_ramPS k (hx i) (hneg i)
  exact ⟨∏ i, a i, fun i =>
    mem_range_ramPS_of_dvd k (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (ha i)⟩

/-- The ramified power series map with values in the Puiseux field. -/
noncomputable def ramPuiseux (a : ℕ+) : PowerSeries k →+* puiseux k :=
  (ramPS k a).codRestrict (puiseux k) (ramPS_mem_puiseux k a)

/-- The ramification into Puiseux series, as Hahn series. -/
theorem coe_ramPuiseux (a : ℕ+) (y : PowerSeries k) :
    ((ramPuiseux k a y : puiseux k) : HahnSeries ℚ k) = ramPS k a y := rfl

end SeriesFields
