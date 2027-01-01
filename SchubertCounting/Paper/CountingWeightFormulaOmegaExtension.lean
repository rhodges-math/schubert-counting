module

public import SchubertCounting.Paper.CountingGaussTransferExtension
public import SchubertCounting.Paper.CountingSpanValue

/-!
# Extending a valuation with divisible values to an algebraic extension

Lemma 2.33 and the identification after it: for an algebraic extension `F ⊆ E` and a
valuation `v` on `F` with values in an ordered `ℚ`-vector space `Γ`, a valuation ring of `E`
dominating that of `v` defines an extension of `v` with values in `Γ`. A nonzero `h ∈ E` has
some power `h^m` with the same value as some `f ∈ F^×`, and its value is `v(f)/m`.
-/

@[expose] public section

namespace Counting

variable {F E G : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  [LinearOrderedCommGroupWithZero G]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Module ℚ Γ]

section Divisible

variable {Δ : Type*} [AddCommGroup Δ] [Module ℚ Δ]

private theorem nsmul_cancel {m : ℕ} (hm : 0 < m) {x y : Δ} (h : m • x = m • y) : x = y := by
  have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have h' := congrArg (fun z => (m : ℚ)⁻¹ • z) h
  simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hq, one_smul] at h'
  exact h'

private theorem nsmul_inv_smul {m : ℕ} (hm : 0 < m) (x : Δ) : m • ((m : ℚ)⁻¹ • x) = x := by
  have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hq, one_smul]

end Divisible

omit [Module ℚ Γ] in
private theorem val0_pow_nsmul (v : AddValuation F (WithTop Γ)) {x : F} (hx : x ≠ 0) (n : ℕ) :
    val0 v (x ^ n) = n • val0 v x := by
  apply WithTop.coe_inj.mp
  rw [coe_val0 v (pow_ne_zero n hx), v.map_pow, ← coe_val0 v hx, WithTop.coe_nsmul]

private structure PowerValue (w : Valuation E G) (x : E) where
  deg : ℕ
  base : F
  deg_pos : 0 < deg
  base_ne : base ≠ 0
  power_eq : w x ^ deg = w (algebraMap F E base)

private noncomputable def choosePowerValue (w : Valuation E G) {x : E} (hx : x ≠ 0) :
    PowerValue (F := F) w x := Classical.choice (by
  obtain ⟨m, r, hm, hr, hR⟩ := valuation_power_of_isAlgebraic w hx
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
  exact ⟨⟨m, r, hm, hr, hR⟩⟩)

private noncomputable def divValue (v : AddValuation F (WithTop Γ))
    (w : Valuation E G) {x : E} (hx : x ≠ 0) : Γ :=
  let a := choosePowerValue (F := F) w hx
  ((a.deg : ℚ)⁻¹ • val0 v a.base)

variable (v : AddValuation F (WithTop Γ)) (w : Valuation E G)
variable (he : v.toValuation.IsEquiv (w.comap (algebraMap F E)))

include he

omit [Algebra.IsAlgebraic F E] [Module ℚ Γ] in
private theorem base_le_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    val0 v a ≤ val0 v b ↔ w (algebraMap F E b) ≤ w (algebraMap F E a) := by
  have h := he b a
  change v a ≤ v b ↔ w (algebraMap F E b) ≤ w (algebraMap F E a) at h
  rwa [← coe_val0 v ha, ← coe_val0 v hb, WithTop.coe_le_coe] at h

private theorem deg_nsmul_divValue {x : E} (hx : x ≠ 0) (a : PowerValue (F := F) w x) :
    a.deg • divValue v w hx = val0 v a.base := by
  let b := choosePowerValue (F := F) w hx
  have hb : b.deg • divValue v w hx = val0 v b.base := nsmul_inv_smul b.deg_pos _
  have hpow : w (algebraMap F E (b.base ^ a.deg)) = w (algebraMap F E (a.base ^ b.deg)) := by
    rw [map_pow, map_pow, map_pow, map_pow, ← a.power_eq, ← b.power_eq,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hv : v (b.base ^ a.deg) = v (a.base ^ b.deg) := he.eq_iff.mpr hpow
  have hval : val0 v (b.base ^ a.deg) = val0 v (a.base ^ b.deg) := by rw [val0, val0, hv]
  rw [val0_pow_nsmul v b.base_ne, val0_pow_nsmul v a.base_ne, ← hb, smul_comm] at hval
  exact nsmul_cancel b.deg_pos hval

private theorem divValue_base {x : F} (hx : x ≠ 0) :
    divValue v w ((_root_.map_ne_zero (algebraMap F E)).mpr hx) = val0 v x := by
  have h := deg_nsmul_divValue v w he ((_root_.map_ne_zero (algebraMap F E)).mpr hx)
    ⟨1, x, Nat.one_pos, hx, pow_one _⟩
  simpa using h

private theorem divValue_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    divValue v w (mul_ne_zero hx hy) = divValue v w hx + divValue v w hy := by
  let a := choosePowerValue (F := F) w hx
  let b := choosePowerValue (F := F) w hy
  have hprod : w (x * y) ^ (a.deg * b.deg) =
      w (algebraMap F E (a.base ^ b.deg * b.base ^ a.deg)) := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      ← a.power_eq, ← b.power_eq, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b.deg a.deg]
  let c : PowerValue (F := F) w (x * y) :=
    ⟨a.deg * b.deg, a.base ^ b.deg * b.base ^ a.deg, Nat.mul_pos a.deg_pos b.deg_pos,
      mul_ne_zero (pow_ne_zero _ a.base_ne) (pow_ne_zero _ b.base_ne), hprod⟩
  have hc := deg_nsmul_divValue v w he (mul_ne_zero hx hy) c
  have ha := deg_nsmul_divValue v w he hx a
  have hb := deg_nsmul_divValue v w he hy b
  apply nsmul_cancel c.deg_pos
  calc c.deg • divValue v w (mul_ne_zero hx hy)
      = val0 v (a.base ^ b.deg * b.base ^ a.deg) := hc
    _ = b.deg • val0 v a.base + a.deg • val0 v b.base := by
      rw [val0_mul v (pow_ne_zero _ a.base_ne) (pow_ne_zero _ b.base_ne),
        val0_pow_nsmul v a.base_ne, val0_pow_nsmul v b.base_ne]
    _ = (a.deg * b.deg) • (divValue v w hx + divValue v w hy) := by
      rw [nsmul_add, mul_nsmul, mul_nsmul', ha, hb]

private theorem divValue_le_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    divValue v w hx ≤ divValue v w hy ↔ w y ≤ w x := by
  let a := choosePowerValue (F := F) w hx
  let b := choosePowerValue (F := F) w hy
  have hab : a.deg * b.deg ≠ 0 := Nat.mul_ne_zero a.deg_pos.ne' b.deg_pos.ne'
  have hv := base_le_iff v w he (pow_ne_zero b.deg a.base_ne) (pow_ne_zero a.deg b.base_ne)
  have hxa : w (algebraMap F E (a.base ^ b.deg)) = w x ^ (a.deg * b.deg) := by
    rw [map_pow, map_pow, ← a.power_eq, ← pow_mul]
  have hyb : w (algebraMap F E (b.base ^ a.deg)) = w y ^ (a.deg * b.deg) := by
    rw [map_pow, map_pow, ← b.power_eq, ← pow_mul, Nat.mul_comm]
  have ha := deg_nsmul_divValue v w he hx a
  have hb := deg_nsmul_divValue v w he hy b
  have hX : (a.deg * b.deg) • divValue v w hx = b.deg • val0 v a.base := by
    rw [mul_nsmul, ha]
  have hY : (a.deg * b.deg) • divValue v w hy = a.deg • val0 v b.base := by
    rw [mul_nsmul', hb]
  rw [← nsmul_le_nsmul_iff_right hab, hX, hY, ← val0_pow_nsmul v a.base_ne,
    ← val0_pow_nsmul v b.base_ne, hv, hxa, hyb, pow_le_pow_iff_left₀ zero_le zero_le hab]

omit he

private noncomputable def divValFun (x : E) : WithTop Γ :=
  open scoped Classical in
  if hx : x = 0 then ⊤ else ↑(divValue v w hx)

private theorem divValFun_apply {x : E} (hx : x ≠ 0) :
    divValFun v w x = (↑(divValue v w hx) : WithTop Γ) := by
  simp [divValFun, hx]

include he in
private noncomputable def divValuation : AddValuation E (WithTop Γ) :=
  AddValuation.of (divValFun v w) (by simp [divValFun]) (by
    have h : divValue v w (x := 1) one_ne_zero = 0 := by
      simpa only [map_one, val0_one] using (divValue_base v w he (one_ne_zero : (1 : F) ≠ 0))
    rw [divValFun_apply _ _ one_ne_zero, h, WithTop.coe_zero]) (by
    intro x y
    by_cases hx : x = 0
    · subst x
      rw [zero_add]
      simp [divValFun]
    by_cases hy : y = 0
    · subst y
      rw [add_zero]
      simp [divValFun]
    by_cases hxy : x + y = 0
    · simp [hxy, divValFun]
    rw [divValFun_apply _ _ hx, divValFun_apply _ _ hy, divValFun_apply _ _ hxy,
      min_le_iff, WithTop.coe_le_coe, WithTop.coe_le_coe,
      divValue_le_iff v w he hx hxy, divValue_le_iff v w he hy hxy]
    exact le_max_iff.mp (w.map_add x y)) (by
    intro x y
    by_cases hx : x = 0
    · subst x
      simp [divValFun]
    by_cases hy : y = 0
    · subst y
      simp [divValFun]
    rw [divValFun_apply _ _ hx, divValFun_apply _ _ hy,
      divValFun_apply _ _ (mul_ne_zero hx hy), divValue_mul v w he hx hy, WithTop.coe_add])

omit [Module ℚ Γ] in
private theorem val0_eq_of_coe {ν : AddValuation E (WithTop Γ)} {x : E} {g : Γ}
    (h : ν x = ↑g) : val0 ν x = g := by
  rw [val0, h, WithTop.untopD_coe]

variable (F) in
/-- **Lemma 2.33 with values in an ordered `ℚ`-vector space.** A valuation `v` on `F` with
values in an ordered `ℚ`-vector space `Γ` extends to a valuation `ν` on an algebraic extension
`E` with values in `Γ`. For each `h ∈ E^×` there are `m > 0` and `f ∈ F^×` with
`m ν(h) = v(f)`, that is `ν(h) = v(f)/m`. -/
theorem exists_divisible_addVal_extension (v : AddValuation F (WithTop Γ)) :
    ∃ ν : AddValuation E (WithTop Γ), (∀ r, ν (algebraMap F E r) = v r) ∧
      ∀ x : E, x ≠ 0 → ∃ (m : ℕ) (r : F), 0 < m ∧ r ≠ 0 ∧ m • val0 ν x = val0 v r := by
  obtain ⟨V, hV⟩ := exists_equiv_valuation_comap (E := E) v.toValuation
  let w := V.valuation
  let ν := divValuation v w hV
  have hν {x : E} (hx : x ≠ 0) : ν x = ↑(divValue v w hx) := divValFun_apply v w hx
  refine ⟨ν, fun r => ?_, fun x hx => ?_⟩
  · by_cases hr : r = 0
    · simp [hr]
    · rw [hν ((_root_.map_ne_zero _).mpr hr), divValue_base v w hV hr, coe_val0 v hr]
  · let a := choosePowerValue (F := F) w hx
    refine ⟨a.deg, a.base, a.deg_pos, a.base_ne, ?_⟩
    rw [val0_eq_of_coe (hν hx)]
    exact deg_nsmul_divValue v w hV hx a

end Counting
