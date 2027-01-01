module

public import SchubertCounting.Paper.CountingGaussTransferExtension
public import SchubertCounting.Paper.CountingSpanValue
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Normalizing algebraic extensions of real valuations

Each nonzero extension value has a positive multiple belonging to the base
field. Its real value is the corresponding base value divided by that
integer. The ordering and arithmetic agree for any choices of such multiples.
-/

@[expose] public section

namespace Counting

variable {F E G : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  [LinearOrderedCommGroupWithZero G]

private theorem val0_pow_real (v : AddValuation F (WithTop ℝ)) {x : F} (hx : x ≠ 0) (n : ℕ) :
    val0 v (x ^ n) = (n : ℝ) * val0 v x := by
  apply WithTop.coe_inj.mp
  rw [coe_val0 v (pow_ne_zero n hx), v.map_pow, ← coe_val0 v hx, ← WithTop.coe_nsmul,
    nsmul_eq_mul]

/-- A positive power of the value of `x` that is the value of a nonzero base field
element: `w x ^ deg = w base`. -/
structure ValueMultiple (w : Valuation E G) (x : E) where
  /-- The exponent of the power of the value of `x`. -/
  deg : ℕ
  /-- The base field element whose value is that power. -/
  base : F
  deg_pos : 0 < deg
  base_ne : base ≠ 0
  power_eq : w x ^ deg = w (algebraMap F E base)

/-- A chosen value multiple of a nonzero element of the algebraic extension. -/
noncomputable def chooseValueMultiple (w : Valuation E G) {x : E} (hx : x ≠ 0) :
    ValueMultiple (F := F) w x := Classical.choice (by
  have ha : IsAlgebraic F x := Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨m, r, hm, hr, hR⟩ := valuation_power_of_isAlgebraic w hx ha
  exact ⟨⟨m, r, hm, hr, hR⟩⟩)

/-- The real value of a nonzero element: the base value of a chosen multiple divided by
its degree. -/
noncomputable def normValue (v : AddValuation F (WithTop ℝ))
    (w : Valuation E G) {x : E} (hx : x ≠ 0) : ℝ :=
  let a := chooseValueMultiple (F := F) w hx
  val0 v a.base / a.deg

variable (v : AddValuation F (WithTop ℝ)) (w : Valuation E G)
variable (he : v.toValuation.IsEquiv (w.comap (algebraMap F E)))

include he

omit [Algebra.IsAlgebraic F E] in
private theorem base_value_le_iff {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    val0 v a ≤ val0 v b ↔ w (algebraMap F E b) ≤ w (algebraMap F E a) := by
  have h := he b a
  change v a ≤ v b ↔ w (algebraMap F E b) ≤ w (algebraMap F E a) at h
  rwa [← coe_val0 v ha, ← coe_val0 v hb, WithTop.coe_le_coe] at h

private theorem normValue_eq {x : E} (hx : x ≠ 0) (a : ValueMultiple (F := F) w x) :
    normValue v w hx = val0 v a.base / a.deg := by
  let b := chooseValueMultiple (F := F) w hx
  have hpow : w (algebraMap F E (b.base ^ a.deg)) = w (algebraMap F E (a.base ^ b.deg)) := by
    rw [map_pow, map_pow, map_pow, map_pow, ← a.power_eq, ← b.power_eq,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hv : v (b.base ^ a.deg) = v (a.base ^ b.deg) := he.eq_iff.mpr hpow
  have hval : val0 v (b.base ^ a.deg) = val0 v (a.base ^ b.deg) := by rw [val0, val0, hv]
  rw [val0_pow_real v b.base_ne, val0_pow_real v a.base_ne] at hval
  change val0 v b.base / b.deg = val0 v a.base / a.deg
  have ha : 0 < (a.deg : ℝ) := by exact_mod_cast a.deg_pos
  have hb : 0 < (b.deg : ℝ) := by exact_mod_cast b.deg_pos
  exact (div_eq_div_iff hb.ne' ha.ne').mpr (by simpa only [mul_comm] using hval)

private theorem normValue_base {x : F} (hx : x ≠ 0) :
    normValue v w ((_root_.map_ne_zero (algebraMap F E)).mpr hx) = val0 v x := by
  have h := normValue_eq v w he ((_root_.map_ne_zero (algebraMap F E)).mpr hx)
    ⟨1, x, Nat.one_pos, hx, pow_one _⟩
  simpa using h

private theorem normValue_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    normValue v w (mul_ne_zero hx hy) = normValue v w hx + normValue v w hy := by
  let a := chooseValueMultiple (F := F) w hx
  let b := chooseValueMultiple (F := F) w hy
  have hprod : w (x * y) ^ (a.deg * b.deg) =
      w (algebraMap F E (a.base ^ b.deg * b.base ^ a.deg)) := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      ← a.power_eq, ← b.power_eq, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b.deg a.deg]
  let c : ValueMultiple (F := F) w (x * y) :=
    ⟨a.deg * b.deg, a.base ^ b.deg * b.base ^ a.deg, Nat.mul_pos a.deg_pos b.deg_pos,
      mul_ne_zero (pow_ne_zero _ a.base_ne) (pow_ne_zero _ b.base_ne), hprod⟩
  rw [normValue_eq v w he (mul_ne_zero hx hy) c, normValue_eq v w he hx a, normValue_eq v w he hy b]
  change val0 v (a.base ^ b.deg * b.base ^ a.deg) / (↑(a.deg * b.deg) : ℝ) =
    val0 v a.base / a.deg + val0 v b.base / b.deg
  rw [val0_mul v (pow_ne_zero _ a.base_ne) (pow_ne_zero _ b.base_ne),
    val0_pow_real v a.base_ne, val0_pow_real v b.base_ne, Nat.cast_mul]
  have ha : 0 < (a.deg : ℝ) := by exact_mod_cast a.deg_pos
  have hb : 0 < (b.deg : ℝ) := by exact_mod_cast b.deg_pos
  field_simp

private theorem normValue_le_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    normValue v w hx ≤ normValue v w hy ↔ w y ≤ w x := by
  let a := chooseValueMultiple (F := F) w hx
  let b := chooseValueMultiple (F := F) w hy
  have ha : 0 < (a.deg : ℝ) := by exact_mod_cast a.deg_pos
  have hb : 0 < (b.deg : ℝ) := by exact_mod_cast b.deg_pos
  have hv := base_value_le_iff v w he (pow_ne_zero b.deg a.base_ne) (pow_ne_zero a.deg b.base_ne)
  have hxa : w (algebraMap F E (a.base ^ b.deg)) = w x ^ (a.deg * b.deg) := by
    rw [map_pow, map_pow, ← a.power_eq, ← pow_mul]
  have hyb : w (algebraMap F E (b.base ^ a.deg)) = w y ^ (a.deg * b.deg) := by
    rw [map_pow, map_pow, ← b.power_eq, ← pow_mul, Nat.mul_comm]
  rw [val0_pow_real v a.base_ne, val0_pow_real v b.base_ne, hxa, hyb,
    pow_le_pow_iff_left₀ zero_le zero_le
      (Nat.mul_ne_zero a.deg_pos.ne' b.deg_pos.ne')] at hv
  change val0 v a.base / a.deg ≤ val0 v b.base / b.deg ↔ _
  rw [div_le_div_iff₀ ha hb]
  simpa only [mul_comm] using hv

omit he

/-- The normalized value on the extension, equal to `⊤` at zero. -/
noncomputable def normValFun (x : E) : WithTop ℝ :=
  open scoped Classical in
  if hx : x = 0 then ⊤ else ↑(normValue v w hx)

private theorem normValFun_apply {x : E} (hx : x ≠ 0) :
    normValFun v w x = (↑(normValue v w hx) : WithTop ℝ) := by
  simp [normValFun, hx]

include he in
/-- The normalized additive valuation on an algebraic extension. -/
noncomputable def normalizedValuation : AddValuation E (WithTop ℝ) :=
  AddValuation.of (normValFun v w) (by simp [normValFun]) (by
    have h : normValue v w (x := 1) one_ne_zero = 0 := by
      simpa only [map_one, val0_one] using (normValue_base v w he (one_ne_zero : (1 : F) ≠ 0))
    rw [normValFun_apply _ _ one_ne_zero, h, WithTop.coe_zero]) (by
    intro x y
    by_cases hx : x = 0
    · subst x
      rw [zero_add]
      simp [normValFun]
    by_cases hy : y = 0
    · subst y
      rw [add_zero]
      simp [normValFun]
    by_cases hxy : x + y = 0
    · simp [hxy, normValFun]
    rw [normValFun_apply _ _ hx, normValFun_apply _ _ hy, normValFun_apply _ _ hxy,
      min_le_iff, WithTop.coe_le_coe, WithTop.coe_le_coe,
      normValue_le_iff v w he hx hxy, normValue_le_iff v w he hy hxy]
    exact le_max_iff.mp (w.map_add x y)) (by
    intro x y
    by_cases hx : x = 0
    · subst x
      simp [normValFun]
    by_cases hy : y = 0
    · subst y
      simp [normValFun]
    rw [normValFun_apply _ _ hx, normValFun_apply _ _ hy,
      normValFun_apply _ _ (mul_ne_zero hx hy), normValue_mul v w he hx hy, WithTop.coe_add])

/-- A real additive valuation extends to an algebraic extension. Each nonzero
extension value is a base value divided by a positive integer. -/
theorem exists_real_addVal_extension (v : AddValuation F (WithTop ℝ)) :
    ∃ ν : AddValuation E (WithTop ℝ), (∀ r, ν (algebraMap F E r) = v r) ∧
      ∀ x : E, x ≠ 0 → ∃ (m : ℕ) (r : F), 0 < m ∧ r ≠ 0 ∧ val0 ν x = val0 v r / m := by
  obtain ⟨V, hV⟩ := exists_equiv_valuation_comap (E := E) v.toValuation
  let w := V.valuation
  let ν := normalizedValuation v w hV
  refine ⟨ν, ?_, ?_⟩
  · intro r
    by_cases hr : r = 0
    · simp [hr]
    · change normValFun v w (algebraMap F E r) = v r
      rw [normValFun_apply _ _ ((_root_.map_ne_zero _).mpr hr), normValue_base v w hV hr,
        coe_val0 v hr]
  · intro x hx
    let a := chooseValueMultiple (F := F) w hx
    refine ⟨a.deg, a.base, a.deg_pos, a.base_ne, ?_⟩
    rw [val0, show ν x = normValFun v w x from rfl, normValFun_apply v w hx]
    rfl

end Counting
